import Base
import ./plan.bend as Plan
import ./reconcile.bend as Reconcile
import ./outcome.bend as Outcome
import ./preview-read.bend as Preview
import ./review.bend as Review
import ./queries.bend as Q
import ./allowances.bend as Allowances
import ./result.bend as R
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def query(command: String, frozen: Bool) -> String:
  match command:
    case "status":
      Q.status()
    case "evm-show":
      Q.evm()
    case "evm-token-show":
      Q.erc20() ++ " AND id=?2"
    case "sol-show":
      Q.sol()
    case "sol-token-show":
      Q.spl() ++ " AND id=?2"
    case "hyper-show":
      Q.hyper()
    case btc:
      Q.ledger(frozen) ++ Q.btc(btc)

def sync(command: String) -> String:
  match command:
    case "evm-show": "evm-sync"
    case "evm-token-show": "evm-token"
    case "sol-show": "sol-sync"
    case "sol-token-show": "sol-token"
    case "hyper-show": "hyper-sync"
    case _: "sync"

def tokens(+db: U32, +name: String) -> IO(String):
  do IO<String>:
    chain : String <- R.scalar(db, "tokens", "SELECT chain FROM profiles WHERE name=?", [name])
    +sol : Bool = String.eq(chain, "sol")
    saved : Bool <- R.present(~(handle => cmd => sql => args => R.scalar(handle, cmd, sql, args)), db, "tokens", Bool.pick(String, sol, "spl", "erc20"), "name=?", [name])
    Bool.pick(Unit -> IO(String), saved, _ => R.scalar(db, "tokens", Q.tokens(Bool.pick(String, sol, Q.spl(), Q.erc20())), [name]), _ => IO.pure(String, "{\"tokens\":[]}"))(Unit{})

def addresses(+db: U32, +name: String) -> IO(String):
  do IO<String>:
    chain : String <- R.scalar(db, "addresses", "SELECT chain FROM profiles WHERE name=?", [name])
    R.require(String.eq(chain, "btc"), "addresses", "unsupported", "Only Bitcoin accounts have reserved addresses")
    +tables : String <- R.scalar(db, "addresses", "SELECT CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='receive_addresses') THEN 'saved' " ++
      "WHEN (SELECT count(*) FROM sqlite_master WHERE name IN ('cursors','descriptors'))=2 THEN 'legacy' ELSE 'empty' END", [])
    Bool.pick(Unit -> IO(String), String.eq(tables, "empty"), _ => IO.pure(String, "{\"addresses\":[]}"), _ => R.scalar(db, "addresses", Q.addresses(String.eq(tables, "saved")), [name]))(Unit{})

def report(db: U32, command: String) -> IO(String):
  match command:
    case "history":
      R.scalar(db, "history", "SELECT CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='tracked') THEN 'history' ELSE 'outputs' END", [])
    case other:
      IO.pure(String, other)

def plan_command(+command: String) -> Bool:
  String.eq(command, "plan") || String.eq(command, "preview") || String.eq(command, "review") || String.eq(command, "outcome") || String.eq(command, "reconcile")

def account_command(+command: String) -> Bool:
  String.eq(command, "addresses") || String.eq(command, "tokens") || String.eq(command, "plans") || String.eq(command, "payments") || String.eq(command, "evm-allowances")

def payment(review: Bool, plan: Bool, outcome: Bool, db: U32, id: String) -> IO(String):
  match review plan outcome:
    case True{} _ _: Review.review(db, id)
    case _ True{} _: Plan.export(db, id)
    case _ _ True{}: Outcome.run(db, id)
    case _ _ _: Preview.run(db, id)

def account(db: U32, name: String, command: String) -> IO(String):
  match command:
    case "addresses": addresses(db, name)
    case "tokens": tokens(db, name)
    case "evm-allowances": Allowances.list(db, name)
    case "payments": Outcome.payments(db, name)
    case _: Review.plans(db, name)

def select(plan: Bool, token: Bool, frozen: Bool, +db: U32, +command: String, values: List<&2, String>) -> IO(String):
  match plan token values:
    case True{} _ Con{+id, Nil{}}:
      Bool.pick(Unit -> IO(String), String.eq(command, "reconcile"), _ => Reconcile.read(db, id),
        _ => payment(String.eq(command, "review"), String.eq(command, "plan"), String.eq(command, "outcome"), db, id))(Unit{})
    case _ True{} Con{name, Nil{}}:
      account(db, name, command)
    case _ _ Con{+name, rest}:
      do IO<String>:
        R.snapshot(~(handle => cmd => sql => args => R.scalar(handle, cmd, sql, args)), db, command, name, sync(command))
        report_name : String <- report(db, command)
        R.scalar(db, command, query(report_name, frozen), Con{name, rest})
    case _ _ Nil{}:
      R.scalar(db, command, Q.profiles(), [])

def empty(plan: Bool, command: String, values: List<&2, String>) -> IO(String):
  match plan values:
    case True{} Con{id, Nil{}}: R.no_plan(String, command, id)
    case _ Con{name, _}: R.fail(String, command, "not_found", "No public profile named " ++ name)
    case _ _: IO.pure(String, "{\"profiles\":[]}")

def snapshot(version: String, db: U32, +command: String, values: List<&2, String>) -> IO(String):
  match version:
    case "1":
      select(plan_command(command), account_command(command), False{}, db, command, values)
    case "1f":
      select(plan_command(command), account_command(command), True{}, db, command, values)
    case "0":
      empty(plan_command(command), command, values)
    case _:
      R.fail(String, command, "storage", "Unsupported wallet database version")

def emit(value: String, command: String) -> IO(Unit):
  match value:
    case "overflow":
      R.fail(Unit, command, "storage", "Balance exceeds Bitcoin supply")
    case "invalid":
      R.fail(Unit, command, "storage", "Invalid HYPE amount")
    case object:
      IO.print(R.encode(R.Success{command, object}))

def read(+file: String, +command: String, values: List<&2, String>) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- R.open(file, command)
    version : String <- R.scalar(db, command, "SELECT user_version||CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='frozen') THEN 'f' ELSE '' END FROM pragma_user_version", [])
    value : String <- snapshot(version, db, command, values)
    R.sql(Unit, command, SQL.db.close(db))
    emit(value, command)

def valid(args: List<&2, String>, arity: U32) -> Bool:
  match args arity:
    case [] 0:
      True{}
    case [name] 1:
      R.public(name, 32n)
    case [name, id] 2:
      R.public(name, 32n) && R.public(id, 64n)
    case _ _:
      False{}

def arity(+command: String) -> U32:
  account = String.eq(command, "addresses") || String.eq(command, "tokens") || String.eq(command, "plans") || String.eq(command, "payments") || String.eq(command, "evm-allowances")
  single = account || String.eq(command, "reconcile") || String.eq(command, "outcome") || String.eq(command, "plan") || String.eq(command, "preview") || String.eq(command, "review") ||
           String.eq(command, "balance") || String.eq(command, "history") || String.eq(command, "utxos") ||
           String.eq(command, "evm-show") || String.eq(command, "sol-show") || String.eq(command, "hyper-show")
  pair = String.eq(command, "status") || String.eq(command, "evm-token-show") || String.eq(command, "sol-token-show")
  Bool.pick(U32, String.eq(command, "list"), 0, Bool.pick(U32, single, 1, Bool.pick(U32, pair, 2, 3)))

def plan_name(args: List<&2, String>) -> Bool:
  match args:
    case [id]: R.public(id, 64n)
    case _: False{}

def dispatch(count: U32, +file: String, +command: String, +args: List<&2, String>) -> IO(Unit):
  match count:
    case 3:
      R.fail(Unit, Bool.pick(String, R.public(command, 32n), command, ""), "unsupported", "Unsupported view command")
    case n:
      ok = (valid(args, n) || (plan_command(command) && plan_name(args))) && Bool.not(String.eq(file, "") || String.eq(file, ":memory:"))
      Bool.pick(Unit -> IO(Unit), ok, _ => read(file, command, args), _ => R.fail(Unit, command, "usage", "Invalid wallet account command or arguments"))(Unit{})

def arguments(args: List<String>) -> List<&2, String>:
  match args:
    case Nil{}:
      Nil{}
    case Con{head, tail}:
      Con{head, arguments(tail)}

def run(args: List<String>) -> IO(Unit):
  match args:
    case "--db" <> file <> +command <> rest:
      dispatch(arity(command), file, command, arguments(rest))
    case _:
      R.fail(Unit, "", "usage", "Expected --db FILE COMMAND")
