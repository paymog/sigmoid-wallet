import Base
import ./coins.bend as Coins
import ./ledger.bend as L
import ./store.bend as Store
import ./tracking.bend as Tracking
import ../input.bend as Input
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def status(text: String, spender: String) -> IO(L.Status):
  match text:
    case "spent":
      IO.pure(L.Status, L.Spent{spender})
    case "frozen":
      IO.pure(L.Status, L.Reserved{})
    case "reserved":
      IO.pure(L.Status, L.Reserved{})
    case "confirmed":
      IO.pure(L.Status, L.Confirmed{})
    case "pending":
      IO.pure(L.Status, L.Pending{})
    case "immature":
      IO.pure(L.Status, L.Immature{})
    case _:
      IO.die(L.Status, 1, "Invalid output state")

def rows(fuel: Nat, +stmt: U32, ledger: L.Ledger) -> IO(L.Ledger):
  match fuel:
    case 0n:
      IO.pure(L.Ledger, ledger)
    case 1n+k:
      do IO<L.Ledger>:
        row : Bool <- IO.try(Bool, SQL.stmt.step(stmt))
        Input.check(row, "Missing ledger entry")
        point : String <- IO.try(String, SQL.stmt.column.text(stmt, 0))
        text : String <- IO.try(String, SQL.stmt.column.text(stmt, 1))
        amount : Int.U64 <- Input.require(Int.U64, Int.U64.read(text), "Invalid satoshi amount")
        kind : String <- IO.try(String, SQL.stmt.column.text(stmt, 2))
        spender : String <- IO.try(String, SQL.stmt.column.text(stmt, 3))
        state : L.Status <- status(kind, spender)
        rows(k, stmt, L.observe(ledger, L.Coin{point, amount, state}))

def balance(+db: U32, +name: String) -> IO(String):
  do IO<String>:
    count : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM ledger WHERE name=?", [name])
    n : Nat <- Input.require(Nat, Nat.read(count), "Invalid ledger size")
    +stmt : U32 <- Store.prepare(db, "SELECT txid||':'||vout,CAST(sats AS TEXT),kind,coalesce(spender,'') FROM snapshot WHERE name=?", [name])
    coins : L.Ledger <- rows(n, stmt, [])
    IO.try(Unit, SQL.stmt.finalize(stmt))
    total : Int.U64 <- Input.require(Int.U64, L.spendable(coins), "Balance exceeds Bitcoin supply")
    return "Spendable: " ++ Int.U64.show(total) ++ " sat"

def report(total: Bool, unspent: Bool, db: U32, name: String) -> IO(String):
  match total:
    case True{}:
      balance(db, name)
    case False{}:
      filter = Bool.pick(String, unspent, " AND spender IS NULL", "")
      Store.scalar(db, "SELECT coalesce(group_concat(line,char(10)),'-') FROM (SELECT txid||':'||vout||' '||sats||' sat '||address||' '||kind||coalesce(' by '||spender,'') AS line FROM snapshot WHERE name=?" ++ filter ++ " ORDER BY depth DESC,txid,vout)", [name])

def run(file: String, +command: String, +name: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.snapshot(file, name, "sync")
    tip : String <- Store.scalar(db, "SELECT tip FROM checkpoints WHERE name=?", [name])
    Tracking.schema(db)
    Coins.schema(db)
    Store.execute(db, "CREATE TEMP VIEW snapshot AS SELECT l.*,CASE WHEN status='confirmed' AND EXISTS(SELECT 1 FROM frozen f WHERE f.name=l.name AND f.point=l.txid||':'||l.vout) THEN 'frozen' WHEN status='confirmed' AND r.plan IS NOT NULL THEN 'reserved' ELSE status END AS kind FROM ledger l JOIN profiles p USING(name) LEFT JOIN reservations r ON r.network=p.network AND r.txid=l.txid AND r.vout=l.vout", [])
    result : String <- report(String.eq(command, "balance"), String.eq(command, "utxos"), db, name)
    Store.finish(db)
    IO.print("Snapshot: " ++ tip ++ "\n" ++ result)
