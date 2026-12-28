import Base
import ./account.bend as Account
import ./descriptors.bend as D
import ./core.bend as Core
import ./cursor.bend as C
import ./store.bend as Store
import ../input.bend as Input
import ../bitcoin/psbt.bend as P

def xpub(fields: List<&2, String>) -> IO(String):
  match fields:
    case [_, suffix]:
      IO.pure(String, String.take(suffix, 111n))
    case _:
      IO.die(String, 1, "Invalid stored descriptor")

# A multisig account is identified by its first receive address, which does not depend on key order.
def identity.of(multi: Bool, db: U32, +desc: String) -> IO(String):
  match multi:
    case True{}:
      Store.scalar(db, "SELECT p.address FROM profiles p JOIN descriptors d USING(name) WHERE ? IN (d.receive,d.change) LIMIT 1", [desc])
    case False{}:
      xpub(String.split(desc, ']'))

def identity(db: U32, +desc: String) -> IO(String):
  identity.of(String.starts_with(desc, "wsh("), db, desc)

def expected(multi: Bool, network: String, text: String) -> IO(Unit):
  match multi:
    case True{}:
      Input.check(Account.script_hash(network, text), "Unexpected derived address")
    case False{}:
      Input.check(P.is_some(Account.Account, Account.inspect("btc", network, text)), "Unexpected derived address")

def read(db: U32, key: String, sql: String) -> IO(Nat):
  do IO<Nat>:
    text : String <- Store.scalar(db, sql, [key])
    Input.require(Nat, Nat.read(text), "Invalid branch cursor")

def cursors(+db: U32, +key: String) -> IO(C.Cursors):
  do IO<C.Cursors>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS cursors(xpub TEXT PRIMARY KEY NOT NULL, external INTEGER NOT NULL DEFAULT 0, internal INTEGER NOT NULL DEFAULT 0)", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS recovering(xpub TEXT PRIMARY KEY)", [])
    # Capture old counters once, before discovery can advance them without a reservation.
    Store.execute(db, "CREATE TABLE IF NOT EXISTS receive_legacy AS SELECT xpub,external FROM cursors WHERE external>0", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS receive_addresses(xpub TEXT,position INTEGER,network TEXT,address TEXT NOT NULL,PRIMARY KEY(xpub,position))", [])
    Store.execute(db, "INSERT OR IGNORE INTO cursors(xpub) VALUES(?)", [key])
    external : Nat <- read(db, key, "SELECT CAST(external AS TEXT) FROM cursors WHERE xpub=?")
    internal : Nat <- read(db, key, "SELECT CAST(internal AS TEXT) FROM cursors WHERE xpub=?")
    return C.Cursors{external, internal}

def ready(+db: U32, +key: String) -> IO(C.Cursors):
  do IO<C.Cursors>:
    state : C.Cursors <- cursors(db, key)
    active : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM recovering WHERE xpub=?", [key])
    Input.check(String.eq(active, "0"), "Incomplete recovery. Run restore again")
    return state

def commit(+db: U32, key: String, next: C.Cursors) -> IO(Unit):
  C.Cursors{external, internal} = next
  do IO<Unit>:
    Store.execute(db, "UPDATE cursors SET external=?,internal=? WHERE xpub=?", [Nat.show(external), Nat.show(internal), key])
    Store.finish(db)

def issue(reservation: C.Reservation, +db: U32, +key: String, node: Core.Node, +desc: String, +network: String, change: Bool) -> IO(String):
  C.Reservation{+index, next} = reservation
  do IO<String>:
    +text : String <- D.derive(node, desc, index)
    expected(String.starts_with(desc, "wsh("), network, text)
    Bool.pick(Unit -> IO(Unit), change, _ => IO.pure(Unit, Unit{}), _ => Store.execute(db, "INSERT INTO receive_addresses VALUES(?,?,?,?)", [key, Nat.show(index), network, text]))(Unit{})
    commit(db, key, next)
    return text

def migrate(ready: Bool, legacy: Bool, +db: U32) -> IO(Unit):
  match ready:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        Store.execute(db, "CREATE TABLE discovered(name TEXT PRIMARY KEY)", [])
        Bool.pick(Unit -> IO(Unit), legacy, _ => Store.execute(db, "INSERT INTO discovered SELECT d.name FROM descriptors d JOIN scans r ON r.desc=d.receive JOIN scans c ON c.desc=d.change WHERE r.complete=1 AND c.complete=1 AND r.stamp=c.stamp", []), _ => IO.pure(Unit, Unit{}))(Unit{})

def discoveries(+db: U32) -> IO(Unit):
  do IO<Unit>:
    +tables : String <- Store.scalar(db, "SELECT CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='discovered') THEN 'ready' WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='scans') THEN 'legacy' ELSE 'new' END", [])
    migrate(String.eq(tables, "ready"), String.eq(tables, "legacy"), db)

def warn(change: Bool, +db: U32, +name: String) -> IO(Unit):
  match change:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        discoveries(db)
        seen : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM discovered WHERE name=?", [name])
        Bool.pick(Unit -> IO(Unit), String.eq(seen, "0"), _ => IO.print_err("Warning: The wallet has not checked " ++ name ++ " for used addresses. Run discover first."), _ => IO.pure(Unit, Unit{}))(Unit{})

def reserve(file: String, +name: String, +network: String, node: Core.Node, +change: Bool) -> IO(String):
  column = Bool.pick(String, change, "change", "receive")
  do IO<String>:
    +db : U32 <- Store.open(file)
    +desc : String <- Store.scalar(db, "SELECT " ++ column ++ " FROM descriptors JOIN profiles USING(name) WHERE name=? AND chain='btc' AND network=?", [name, network])
    +key : String <- identity(db, desc)
    state : C.Cursors <- ready(db, key)
    picked : C.Reservation <- Input.require(C.Reservation, C.reserve(change, state), "Bitcoin branch exhausted")
    warn(change, db, name)
    issue(picked, db, key, node, desc, network, change)

def run(file: String, name: String, +network: String, port: String, cookie: String, change: Bool) -> IO(Unit):
  do IO<Unit>:
    node : Core.Node <- Core.connect(network, port, cookie)
    text : String <- reserve(file, name, network, node, change)
    IO.print(text)
