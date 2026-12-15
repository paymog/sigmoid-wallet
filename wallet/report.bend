import Base
import ./ledger.bend as L
import ./store.bend as Store
import ../input.bend as Input
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def status(text: String, spender: String) -> IO(L.Status):
  match text:
    case "spent":
      IO.pure(L.Status, L.Spent{spender})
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
    +stmt : U32 <- Store.prepare(db, "SELECT txid||':'||vout,CAST(sats AS TEXT),status,coalesce(spender,'') FROM ledger WHERE name=?", [name])
    coins : L.Ledger <- rows(n, stmt, [])
    IO.try(Unit, SQL.stmt.finalize(stmt))
    total : Int.U64 <- Input.require(Int.U64, L.spendable(coins), "Balance exceeds Bitcoin supply")
    return "Spendable: " ++ Int.U64.show(total) ++ " sat"

def report(command: String, db: U32, name: String) -> IO(String):
  match command:
    case "balance":
      balance(db, name)
    case _:
      filter = Bool.pick(String, String.eq(command, "utxos"), " AND spender IS NULL", "")
      Store.scalar(db, "SELECT coalesce(group_concat(line,char(10)),'-') FROM (SELECT txid||':'||vout||' '||sats||' sat '||address||' '||status||coalesce(' by '||spender,'') AS line FROM ledger WHERE name=?" ++ filter ++ " ORDER BY depth DESC,txid,vout)", [name])

def run(file: String, command: String, +name: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    tip : String <- Store.scalar(db, "SELECT tip FROM checkpoints WHERE name=?", [name])
    result : String <- report(command, db, name)
    Store.finish(db)
    IO.print("Snapshot: " ++ tip ++ "\n" ++ result)
