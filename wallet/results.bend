import Base
import ./queries.bend as Q
import ./result.bend as R
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def fail(-A: Type, command: String, code: String, message: String) -> IO(A):
  do IO<A>:
    IO.print(R.encode(R.Failure{command, code, message}))
    R => k => Exit{1}

def missing(-A: Type, command: String) -> IO(A):
  fail(A, command, "not_found", "No matching public profile on this chain and network")

def checked(-A: Type, +command: String, result: Result<&1, &1, U32 & String, A>) -> IO(A):
  match result:
    case Done{value}:
      IO.pure(A, value)
    case Fail{(_, +message)}:
      Bool.pick(Unit -> IO(A), String.starts_with(message, "no such table:"), _ => missing(A, command), _ => fail(A, command, "storage", message))(Unit{})

def sql(-A: Type, command: String, action: IO(Result<&1, &1, U32 & String, A>)) -> IO(A):
  IO.bind(Result<&1, &1, U32 & String, A>, A, action, checked(A, command))

def bind(values: List<&2, String>, +command: String, +stmt: U32, +index: U32) -> IO(Unit):
  match values:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{value, rest}:
      do IO<Unit>:
        sql(Unit, command, SQL.stmt.bind.text(stmt, index, value))
        bind(rest, command, stmt, U32.add(index, 1))

def scalar(db: U32, +command: String, query: String, values: List<&2, String>) -> IO(String):
  do IO<String>:
    +stmt : U32 <- sql(U32, command, SQL.stmt.prepare(db, query))
    bind(values, command, stmt, 1)
    found : Bool <- sql(Bool, command, SQL.stmt.step(stmt))
    Bool.pick(Unit -> IO(Unit), found, _ => IO.pure(Unit, Unit{}), _ => missing(Unit, command))(Unit{})
    value : String <- sql(String, command, SQL.stmt.column.text(stmt, 0))
    sql(Unit, command, SQL.stmt.finalize(stmt))
    return value

def query(command: String, frozen: Bool) -> String:
  match command:
    case "list":
      Q.profiles()
    case "status":
      Q.status()
    case "evm-show":
      Q.evm()
    case "evm-token-show":
      Q.erc20()
    case "sol-show":
      Q.sol()
    case "sol-token-show":
      Q.spl()
    case "hyper-show":
      Q.hyper()
    case btc:
      Q.ledger(frozen) ++ Q.btc(btc)

def snapshot(version: String, db: U32, +command: String, values: List<&2, String>) -> IO(String):
  match version:
    case "1":
      scalar(db, command, query(command, False{}), values)
    case "1f":
      scalar(db, command, query(command, True{}), values)
    case "0":
      Bool.pick(Unit -> IO(String), String.eq(command, "list"), _ => IO.pure(String, "{\"profiles\":[]}"), _ => missing(String, command))(Unit{})
    case _:
      fail(String, command, "storage", "Unsupported wallet database version")

def emit(value: String, command: String) -> IO(Unit):
  match value:
    case "overflow":
      fail(Unit, command, "storage", "Balance exceeds Bitcoin supply")
    case "invalid":
      fail(Unit, command, "storage", "Invalid HYPE amount")
    case object:
      IO.print(R.encode(R.Success{command, object}))

def execute(+db: U32, +command: String, statement: String) -> IO(Unit):
  do IO<Unit>:
    +stmt : U32 <- sql(U32, command, SQL.stmt.prepare(db, statement))
    _ : Bool <- sql(Bool, command, SQL.stmt.step(stmt))
    sql(Unit, command, SQL.stmt.finalize(stmt))

def read(+file: String, +command: String, values: List<&2, String>) -> IO(Unit):
  do IO<Unit>:
    f : File <- sql(File, command, File.open(file, "r"))
    File.close(f)
    +db : U32 <- sql(U32, command, SQL.db.open(file))
    execute(db, command, "PRAGMA query_only=ON")
    execute(db, command, "BEGIN")
    version : String <- scalar(db, command, "SELECT user_version||CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='frozen') THEN 'f' ELSE '' END FROM pragma_user_version", [])
    value : String <- snapshot(version, db, command, values)
    sql(Unit, command, SQL.db.close(db))
    emit(value, command)

def identifier(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, rest}:
      digit = U32.is_le(48, c) && U32.is_le(c, 57)
      lower = U32.is_le(97, c) && U32.is_le(c, 122)
      upper = U32.is_le(65, c) && U32.is_le(c, 90)
      (digit || lower || upper || U32.is_eq(c, 45) || U32.is_eq(c, 95)) && identifier(rest)

def public(+text: String, limit: Nat) -> Bool:
  Bool.not(String.eq(text, "") || String.starts_with(text, "xprv") || String.starts_with(text, "tprv")) && Nat.is_le(String.length(text), limit) && identifier(text)

def valid(args: List<&2, String>, arity: U32) -> Bool:
  match args arity:
    case [] 0:
      True{}
    case [name] 1:
      public(name, 32n)
    case [name, id] 2:
      public(name, 32n) && public(id, 64n)
    case _ _:
      False{}

def arity(+command: String) -> U32:
  single = String.eq(command, "balance") || String.eq(command, "history") || String.eq(command, "utxos") ||
           String.eq(command, "evm-show") || String.eq(command, "sol-show") || String.eq(command, "hyper-show")
  pair = String.eq(command, "status") || String.eq(command, "evm-token-show") || String.eq(command, "sol-token-show")
  Bool.pick(U32, String.eq(command, "list"), 0, Bool.pick(U32, single, 1, Bool.pick(U32, pair, 2, 3)))

def dispatch(count: U32, +file: String, +command: String, +args: List<&2, String>) -> IO(Unit):
  match count:
    case 3:
      fail(Unit, Bool.pick(String, public(command, 32n), command, ""), "unsupported", "Unsupported view command")
    case n:
      ok = valid(args, n) && Bool.not(String.eq(file, "") || String.eq(file, ":memory:"))
      Bool.pick(Unit -> IO(Unit), ok, _ => read(file, command, args), _ => fail(Unit, command, "usage", "Invalid wallet account command or arguments"))(Unit{})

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
      fail(Unit, "", "usage", "Expected --db FILE COMMAND")
