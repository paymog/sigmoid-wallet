import Base
import ./core.bend as Core
import ./watch.bend as Watch
import ./receipt.bend as Receipt
import ./descriptors.bend as Descriptor
import ./store.bend as Store
import ./reserve.bend as Reserve
import ./cursor.bend as Cursor
import ./gap.bend as Gap
import ../input.bend as Input

type Scan is Data:
  Scan{db: U32, node: Core.Node, desc: String, tip: String, birthday: Nat, gap: Nat, reserved: Nat, stamp: String, scope: String}

def start(+db: U32, +desc: String, +stamp: String) -> IO(Gap.Progress):
  do IO<Gap.Progress>:
    Store.execute(db, "INSERT INTO scans(desc,stamp) VALUES(?,?) ON CONFLICT(desc) DO UPDATE SET stamp=excluded.stamp, scanned=0, used_until=0, complete=0 WHERE stamp<>excluded.stamp OR complete=1", [desc, stamp])
    Store.execute(db, "DELETE FROM activity WHERE desc=? AND (SELECT scanned FROM scans WHERE desc=?)=0", [desc, desc])
    n : Nat <- Reserve.read(db, desc, "SELECT CAST(scanned AS TEXT) FROM scans WHERE desc=?")
    last : Nat <- Reserve.read(db, desc, "SELECT CAST(used_until AS TEXT) FROM scans WHERE desc=?")
    Store.execute(db, "COMMIT", [])
    return Gap.Progress{n, last}

def record(used: Bool, db: U32, desc: String, index: Nat, address: String) -> IO(Unit):
  match used:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      Store.execute(db, "INSERT INTO activity(desc,idx,address) VALUES(?,?,?)", [desc, Nat.show(index), address])

def checkpoint(scan: Scan, state: Gap.Progress, done: Bool) -> IO(Unit):
  Scan{+db, _, +desc, _, _, _, _, _, _} = scan
  Gap.Progress{n, +last} = state
  do IO<Unit>:
    Store.execute(db, "UPDATE scans SET scanned=?,used_until=?,complete=? WHERE desc=?", [Nat.show(n), Nat.show(last), Bool.pick(String, done, "1", "0"), desc])
    +key : String <- Reserve.identity(db, desc)
    Store.execute(db, "UPDATE cursors SET external=max(external,CAST(? AS INTEGER)) WHERE xpub=? AND EXISTS(SELECT 1 FROM descriptors WHERE receive=?)", [Nat.show(last), key, desc])
    Store.execute(db, "UPDATE cursors SET internal=max(internal,CAST(? AS INTEGER)) WHERE xpub=? AND EXISTS(SELECT 1 FROM descriptors WHERE change=?)", [Nat.show(last), key, desc])
    Store.execute(db, "COMMIT", [])

def inspect(scan: Scan, state: Gap.Progress) -> IO(Gap.Progress):
  Scan{+db, +node, +desc, _, _, _, _, _, _} = scan
  Gap.Progress{+index, +last} = state
  do IO<Gap.Progress>:
    +address : String <- Descriptor.derive(node, desc, index)
    +seen : Bool <- Watch.used(node, address)
    record(seen, db, desc, index, address)
    return Gap.observe(seen, Gap.Progress{index, last})

def window(fuel: Nat, +scan: Scan, state: Gap.Progress) -> IO(Gap.Progress):
  match fuel:
    case 0n:
      IO.pure(Gap.Progress, state)
    case 1n+k:
      do IO<Gap.Progress>:
        next : Gap.Progress <- inspect(scan, state)
        window(k, scan, next)

def check_tip(node: Core.Node, tip: String) -> IO(Unit):
  do IO<Unit>:
    current : String <- Watch.tip(node)
    Input.check(String.eq(current, tip), "Incomplete history: chain changed. Run discovery again")

def batch(scan: Scan, state: Gap.Progress) -> IO(Gap.Progress):
  Scan{+db, +node, +desc, +tip, +birthday, +gap, +reserved, +stamp, +scope} = scan
  Gap.Progress{+n, +last} = state
  +end = Nat.add(gap, n)
  +ctx : Scan = Scan{db, node, desc, tip, birthday, gap, reserved, stamp, scope}
  do IO<Gap.Progress>:
    Input.check(Nat.is_le(end, 1000000n), "Incomplete history: Core descriptor range limit reached")
    Receipt.ensure(db, node, scope, desc, birthday, end, n)
    Store.execute(db, "BEGIN IMMEDIATE", [])
    saved : String <- Store.scalar(db, "SELECT stamp FROM scans WHERE desc=? AND scanned=? AND complete=0", [desc, Nat.show(n)])
    Input.check(String.eq(stamp, saved), "Concurrent scan. Run discovery again")
    +next : Gap.Progress <- window(gap, ctx, Gap.Progress{n, last})
    check_tip(node, tip)
    checkpoint(ctx, next, Gap.complete(next, gap, reserved))
    return next

def loop(fuel: Nat, done: Bool, +scan: Scan, state: Gap.Progress, +gap: Nat, +reserved: Nat) -> IO(Unit):
  match fuel done:
    case _ True{}:
      IO.pure(Unit, Unit{})
    case 0n False{}:
      IO.die(Unit, 1, "Incomplete history: scan limit reached")
    case 1n+k False{}:
      do IO<Unit>:
        +next : Gap.Progress <- batch(scan, state)
        loop(k, Gap.complete(next, gap, reserved), scan, next, gap, reserved)

def branch(+db: U32, +node: Core.Node, +tip: String, +birthday: Nat, +gap: Nat, +desc: String, +change: Bool, wallet: String, scope: String) -> IO(String):
  +stamp = tip ++ ":" ++ Nat.show(birthday) ++ ":" ++ Nat.show(gap) ++ ":" ++ wallet
  do IO<String>:
    key : String <- Reserve.identity(db, desc)
    cursors : Cursor.Cursors <- Reserve.cursors(db, key)
    +reserved : Nat = Cursor.get(change, cursors)
    state : Gap.Progress <- start(db, desc, stamp)
    loop(1000000n, False{}, Scan{db, node, desc, tip, birthday, gap, reserved, stamp, scope}, state, gap, reserved)
    Store.execute(db, "BEGIN IMMEDIATE", [])
    Store.scalar(db, "SELECT coalesce(group_concat(idx,','),'-') FROM (SELECT idx FROM activity WHERE desc=? ORDER BY idx)", [desc])

def run(file: String, +name: String, +network: String, port: String, cookie: String, +wallet: String, +time: String, +limit: String) -> IO(Unit):
  do IO<Unit>:
    +birthday : Nat <- Input.require(Nat, Nat.read(time), "Expected UNIX birthday in seconds")
    +gap : Nat <- Input.require(Nat, Nat.read(limit), "Expected a gap limit")
    Input.check(Nat.is_le(birthday, 4294967295n) && String.eq(time, Nat.show(birthday)), "Invalid birthday")
    Input.check(Nat.is_lt(0n, gap) && Nat.is_le(gap, 1000n) && String.eq(limit, Nat.show(gap)), "Use a gap limit from 1 to 1000")
    core : Core.Node <- Core.connect(network, port, cookie)
    +node : Core.Node <- Watch.wallet(core, wallet)
    +tip : String <- Watch.tip(node)
    +db : U32 <- Store.open(file)
    receive : String <- Store.scalar(db, "SELECT receive FROM descriptors JOIN profiles USING(name) WHERE name=? AND network=?", [name, network])
    change : String <- Store.scalar(db, "SELECT change FROM descriptors JOIN profiles USING(name) WHERE name=? AND network=?", [name, network])
    Reserve.discoveries(db)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS scans(desc TEXT PRIMARY KEY,stamp TEXT NOT NULL,scanned INTEGER DEFAULT 0,used_until INTEGER DEFAULT 0,complete INTEGER DEFAULT 0)", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS scan_receipts(desc TEXT,wallet TEXT,address TEXT NOT NULL,label TEXT NOT NULL,birthday INTEGER NOT NULL,end_idx INTEGER NOT NULL,PRIMARY KEY(desc,wallet))", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS activity(desc TEXT, idx INTEGER, address TEXT, PRIMARY KEY(desc,idx))", [])
    +scope : String = network ++ ":" ++ wallet
    external : String <- branch(db, node, tip, birthday, gap, receive, False{}, wallet, scope)
    internal : String <- branch(db, node, tip, birthday, gap, change, True{}, wallet, scope)
    check_tip(node, tip)
    Store.execute(db, "INSERT OR IGNORE INTO discovered VALUES(?)", [name])
    Store.finish(db)
    IO.print("Used receive indices: " ++ external ++ "\nUsed change indices: " ++ internal ++ "\nScanned through " ++ tip)
