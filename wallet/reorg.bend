import Base
import ./chain.bend as Chain
import ./core.bend as Core
import ./watch.bend as Watch
import ./store.bend as Store
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def number(s: String) -> IO(Nat):
  Input.require(Nat, Nat.read(s), "Invalid Bitcoin block height")

def ancestor(fuel: Nat, hash: String, +db: U32, +node: Core.Node, active: Nat) -> IO(Nat):
  match fuel hash:
    case _ "":
      IO.pure(Nat, active)
    case 0n _:
      IO.die(Nat, 1, "Could not find the common ancestor")
    case 1n+k id:
      do IO<Nat>:
        header : Json.Val <- Watch.get(node, "getblockheader", [Watch.string(id)])
        +data : String = Bytes.to_string(Json.encode.bytes(header))
        prev : String <- Store.scalar(db, "SELECT CASE WHEN json_extract(?,'$.confirmations')=-1 THEN json_extract(?,'$.previousblockhash') ELSE '' END", [data, data])
        height : String <- Store.scalar(db, "SELECT CAST(json_extract(?,'$.height') AS TEXT)", [data])
        n : Nat <- number(height)
        ancestor(k, prev, db, node, n)

def rows(fuel: Nat, +stmt: U32, prior: Chain.History) -> IO(Chain.History):
  match fuel:
    case 0n:
      IO.pure(Chain.History, prior)
    case 1n+k:
      do IO<Chain.History>:
        row : Bool <- IO.try(Bool, SQL.stmt.step(stmt))
        Input.check(row, "Incomplete Bitcoin journal")
        value : String <- IO.try(String, SQL.stmt.column.text(stmt, 0))
        height : Nat <- number(value)
        ids : String <- IO.try(String, SQL.stmt.column.text(stmt, 1))
        rows(k, stmt, Chain.apply(String.split(ids, ','), height, prior))

def apply(+db: U32, prior: Chain.History) -> IO(Chain.History):
  do IO<Chain.History>:
    count : String <- Store.scalar(db, "SELECT CAST(count(DISTINCT height) AS TEXT) FROM deltas", [])
    n : Nat <- number(count)
    +stmt : U32 <- Store.prepare(db, "SELECT CAST(height AS TEXT),group_concat(txid,',') FROM deltas GROUP BY height ORDER BY height", [])
    history : Chain.History <- rows(n, stmt, prior)
    IO.try(Unit, SQL.stmt.finalize(stmt))
    return history

def save(history: Chain.History, +db: U32, +name: String) -> IO(Unit):
  match history:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{Chain.Entry{height, id}, rest}:
      do IO<Unit>:
        Store.execute(db, "INSERT INTO journal(name,height,txid,doc) SELECT ?,?,txid,doc FROM observed WHERE txid=?", [name, Nat.show(height), id])
        save(rest, db, name)

def reconcile(+db: U32, +name: String, node: Core.Node) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS checkpoints(name TEXT PRIMARY KEY,tip TEXT NOT NULL)", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS journal(name TEXT,height INTEGER,txid TEXT,doc TEXT NOT NULL,PRIMARY KEY(name,txid))", [])
    old : String <- Store.scalar(db, "SELECT coalesce((SELECT tip FROM checkpoints WHERE name=?),'')", [name])
    +tip : Nat <- ancestor(10000000n, old, db, node, 0n)
    Store.execute(db, "CREATE TEMP TABLE deltas AS SELECT height,txid FROM journal WHERE name=?", [name])
    previous : Chain.History <- apply(db, [])
    Store.execute(db, "DELETE FROM deltas", [])
    Store.execute(db, "INSERT INTO deltas SELECT doc->>'blockheight',txid FROM observed o WHERE doc->>'confirmations'>0 AND NOT EXISTS(SELECT 1 FROM journal j WHERE j.name=? AND j.height<=CAST(? AS INTEGER) AND j.txid=o.txid)", [name, Nat.show(tip)])
    replayed : Chain.History <- apply(db, Chain.rewind(previous, tip))
    expected : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM observed WHERE doc->>'confirmations'>0", [])
    Store.execute(db, "DELETE FROM journal WHERE name=?", [name])
    save(replayed, db, name)
    actual : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM journal WHERE name=?", [name])
    Input.check(String.eq(actual, expected), "Missing confirmed transactions after replay")
    mismatch : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM journal j LEFT JOIN observed o ON j.txid=o.txid WHERE name=? AND (o.txid IS NULL OR j.height IS NOT (o.doc->>'blockheight'))", [name])
    Input.check(String.eq(mismatch, "0"), "Incomplete history after block replay")
    Store.execute(db, "DELETE FROM observed WHERE doc->>'confirmations'>0", [])
    Store.execute(db, "INSERT INTO observed SELECT txid,doc FROM journal WHERE name=?", [name])
