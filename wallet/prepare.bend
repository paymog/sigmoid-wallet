import Base
import ./coins.bend as Coins
import ./control.bend as Control
import ./core.bend as Core
import ./store.bend as Store
import ./tracking.bend as Tracking
import ./build.bend as Build
import ./psbt.bend as B
import ./profile.bend as Profile
import ./quote.bend as Quote
import ./payment.bend as Payment
import ./batch.bend as Batch
import bend-kit-files@0.5.0.0/files.bend as Fs
import ./watch.bend as Watch
import ./discover.bend as Discover
import ../bitcoin/address.bend as Addr
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../input.bend as Input
import ../decoding.bend as Decode
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def candidates(+db: U32, name: String, network: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TEMP TABLE candidates AS SELECT l.txid,l.vout,l.sats,j.doc->>'hex' AS raw,substr(a.desc,instr(a.desc,'[')+1,8) AS fingerprint,substr(p.path,1,length(p.path)-4) AS path,substr(a.desc,instr(a.desc,']')+1,111) AS xpub,CASE WHEN a.desc=d.receive THEN '0' ELSE '1' END AS branch,a.idx FROM ledger l JOIN journal j USING(name,txid) JOIN descriptors d USING(name) JOIN profiles p USING(name) JOIN activity a ON a.desc IN (d.receive,d.change) AND a.address=l.address WHERE l.name=? AND l.status='confirmed' AND NOT EXISTS(SELECT 1 FROM reservations r WHERE r.network=? AND r.txid=l.txid AND r.vout=l.vout)", [name, network])

def load(fuel: Nat, +stmt: U32, +net: Addr.Network, +source: Build.Source) -> IO(List<&2, B.Funding>):
  match fuel:
    case 0n:
      IO.pure(List<&2, B.Funding>, [])
    case 1n+k:
      do IO<List<&2, B.Funding>>:
        row : Bool <- IO.try(Bool, SQL.stmt.step(stmt))
        Input.check(row, "Missing funding record")
        text : String <- IO.try(String, SQL.stmt.column.text(stmt, 0))
        coin : B.Funding <- Build.funding(net, String.split(text, ':'), source)
        tail : List<&2, B.Funding> <- load(k, stmt, net, source)
        return coin <> tail

def funds(+db: U32, net: Addr.Network, source: Build.Source) -> IO(List<&2, B.Funding>):
  do IO<List<&2, B.Funding>>:
    size : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM candidates", [])
    count : Nat <- Input.require(Nat, Nat.read(size), "Invalid coin count")
    +stmt : U32 <- Store.prepare(db, "SELECT txid||':'||vout||':'||raw||':'||fingerprint||':'||path||':'||xpub||':'||branch||':'||idx FROM candidates ORDER BY sats DESC,txid,vout", [])
    rows : List<&2, B.Funding> <- load(count, stmt, net, source)
    IO.try(Unit, SQL.stmt.finalize(stmt))
    return rows

def matches(value: Maybe<&1, Json.Val>, tip: String) -> Bool:
  match value:
    case Some{v}:
      Core.equals(v, tip)
    case None{}:
      False{}

def live(value: Json.Val, tip: String) -> IO(Unit):
  match value:
    case Json.Obj{fields}:
      Input.check(matches(Json.get(Json.Obj{fields}, "bestblock"), tip), "Stale coin. Run sync")
    case _:
      IO.die(Unit, 1, "Input already spent. Run sync")

def reserve(inputs: List<&2, Tx.TxIn>, +db: U32, +node: Core.Node, +tip: String, +network: String, +id: String) -> IO(Unit):
  match inputs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{Tx.TxIn{Tx.OutPoint{hash, +index}, _, _, _}, tail}:
      +txid = Decode.hex_encode(List.reverse(&2, Nat, hash))
      do IO<Unit>:
        result : Json.Val <- Watch.get(node, "gettxout", [Watch.string(txid), Watch.number(index), Json.Flag{True{}}])
        live(result, tip)
        Store.execute(db, "INSERT INTO reservations VALUES(?,?,?,?)", [network, txid, Nat.show(index), id])
        reserve(tail, db, node, tip, network, id)

def read_batch(pair: File & Result<&1, &1, U32 & String, String>, size: U32, network: String, rate: Nat, cap: String) -> IO(Payment.Payment & String):
  (f, result) = pair
  do IO<Payment.Payment & String>:
    File.close(f)
    +csv : String <- IO.pass(String, result)
    rows : Batch.Rows <- Input.accepted(Batch.Rows, Batch.parse(csv, network))
    Input.check(Nat.is_eq(String.length(csv), U32.to_nat(size)), "Incomplete or non-ASCII batch")
    payment : Payment.Payment <- Input.require(Payment.Payment, Payment.build(Some{Batch.outputs(rows)}, Some{rate}, cap, 0n, 1n), "Invalid payment total, weight or fee cap")
    return (payment, csv)

def batch(info: Fs.Info, path: String, network: String, rate: Nat, cap: String) -> IO(Payment.Payment & String):
  match info:
    case Fs.Info{Fs.Regular{}, (0, +size), _}:
      do IO<Payment.Payment & String>:
        Input.check(U32.is_le(size, 24576), "Batch exceeds 24 KiB")
        f : File <- IO.try(File, File.open(path, "r"))
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, 24577)
        read_batch(pair, size, network, rate, cap)
    case _: IO.die(Payment.Payment & String, 1, "Expected a regular batch file up to 24 KiB")

def request(args: List<String>, network: String, rate: Nat, cap: String) -> IO(Payment.Payment & String):
  match args:
    case ["--batch", +path]:
      do IO<Payment.Payment & String>:
        info : Fs.Info <- IO.try(Fs.Info, Fs.stat(path))
        batch(info, path, network, rate, cap)
    case pairs:
      do IO<Payment.Payment & String>:
        payment : Payment.Payment <- Input.require(Payment.Payment, Payment.parse(pairs, network, Nat.show(rate), cap, 0n, 1n), "Invalid payment intent")
        return (payment, "")

def save(csv: String, +db: U32, id: String, tx: Tx.Tx, payment: Payment.Payment, encoded: String) -> IO(Unit):
  match csv:
    case "": IO.pure(Unit, Unit{})
    case text:
      count = List.length(&2, Tx.TxOut, Build.txouts(payment))
      change = List.drop(&2, Tx.TxOut, Build.outputs(tx), count)
      do IO<Unit>:
        Input.check(Nat.is_le(String.length(encoded), 1048576n), "Batch PSBT exceeds 1 MiB")
        Store.execute(db, "CREATE TABLE IF NOT EXISTS batches(plan TEXT PRIMARY KEY,csv TEXT NOT NULL,change_hex TEXT NOT NULL)", [])
        Store.execute(db, "INSERT INTO batches VALUES(?,?,?)", [id, text, Decode.hex_encode(Tx.outs(change))])

def fund(+allowed: Maybe<&2, Control.Points>, list: String, file: String, +name: String, +network: String, +node: Core.Node, +id: String, rate: Nat, cap: String, intent: Payment.Payment & String) -> IO(Unit):
  (+payment, csv) = intent
  do IO<Unit>:
    +net : Addr.Network <- Build.network(network)
    +db : U32 <- Store.snapshot(file, name, "sync")
    Tracking.schema(db)
    +desc : String <- Store.scalar(db, "SELECT change FROM descriptors JOIN profiles USING(name) WHERE name=? AND network=?", [name, network])
    +source : Build.Source <- Build.source(desc, net)
    +tip : String <- Store.scalar(db, "SELECT tip FROM checkpoints WHERE name=?", [name])
    Discover.check_tip(node, tip)
    rules : Control.Rules <- Coins.rules(db, name, allowed)
    candidates(db, name, network)
    Store.execute(db, "DELETE FROM candidates WHERE txid||':'||vout IN (SELECT point FROM frozen WHERE name=?)", [name])
    Coins.restrict(allowed, db, list)
    coins : List<&2, B.Funding> <- funds(db, net, source)
    +encoded : String <- Build.construct(rules, db, desc, net, coins, payment, source)
    raw : P.Psbt <- Input.require(P.Psbt, P.parse.base64(encoded), "Invalid payment file")
    +tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(raw), "Missing unsigned transaction")
    save(csv, db, id, tx, payment, encoded)
    reserve(Tx.inputs(tx), db, node, tip, network, id)
    recipients : String = Decode.hex_encode(Tx.outs(Build.txouts(payment)))
    Store.execute(db, "INSERT INTO plans(id,name,network,tip,recipients,rate,cap,psbt) VALUES(?,?,?,?,?,?,?,?)", [id, name, network, tip, recipients, Nat.show(rate), cap, encoded])
    Store.finish(db)
    IO.print(encoded)

def prepare(allowed: Maybe<&2, Control.Points>, list: String, file: String, name: String, +network: String, node: Core.Node, +id: String, +rate: Nat, +cap: String, outputs: List<String>) -> IO(Unit):
  do IO<Unit>:
    Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
    intent : Payment.Payment & String <- request(outputs, network, rate, cap)
    fund(allowed, list, file, name, network, node, id, rate, cap, intent)

def finish(cancel: Bool, +db: U32, +id: String, saved: String) -> IO(Unit):
  match cancel:
    case False{}:
      do IO<Unit>:
        Store.finish(db)
        IO.print(saved)
    case True{}:
      do IO<Unit>:
        Store.execute(db, "UPDATE plans SET state='abandoned' WHERE id=?", [id])
        Store.execute(db, "DELETE FROM reservations WHERE plan=?", [id])
        Store.execute(db, "DELETE FROM settled WHERE plan=?", [id])
        Store.finish(db)
        IO.print("Abandoned " ++ id)

def local(file: String, cancel: Bool, +id: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.plan(file, id, "plans")
    Tracking.schema(db)
    saved : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    finish(cancel, db, id, saved)

def constrained(only: Bool, first: String, +second: String, rest: List<String>, file: String, name: String, network: String, node: Core.Node, id: String, rate: Nat, cap: String) -> IO(Unit):
  match only:
    case True{}:
      prepare(Some{String.split(second, ',')}, second, file, name, network, node, id, rate, cap, rest)
    case False{}:
      prepare(None{}, "", file, name, network, node, id, rate, cap, first <> second <> rest)

def run(args: List<String>, file: String, name: String, +network: String, port: String, cookie: String) -> IO(Unit):
  match args:
    case id <> mode <> text <> cap <> +first <> second <> rest:
      do IO<Unit>:
        +node : Core.Node <- Core.connect(network, port, cookie)
        +rate : Nat <- Quote.rate(mode, text, node)
        reply : Core.Reply <- Core.call(node, "getmempoolinfo", [])
        result : Json.Val <- Core.require(reply)
        policy : Quote.Policy <- Quote.policy(result)
        Quote.check(policy, rate)
        constrained(String.eq(first, "--only"), first, second, rest, file, name, network, node, id, rate, cap)
    case _:
      IO.die(Unit, 2, "Expected PLAN (--rate SAT_VB | --blocks TARGET) MAX_FEE_SAT [--only POINTS] (ADDRESS BTC ... | --batch FILE)")
