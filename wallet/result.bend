import Base
import ../evm/intent.bend as I
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type Response is Data:
  Success{command: String, object: String}
  Failure{command: String, code: String, message: String}

def point(ascii: Bool, a: Array<U32>, len: U32, i: U32, first: U32) -> Array<U32> & Json.Cp:
  match ascii:
    case True{}:
      (a, Json.Cp{first, 1})
    case False{}:
      Json.utf8.at(a, len, i, first)

def at(pair: Array<U32> & U32, len: U32, i: U32) -> Array<U32> & Json.Cp:
  (buf, +first) = pair
  point(U32.is_lt(first, 128), buf, len, i, first)

# Bytes.to_string widens bytes. IO.print needs Unicode code points.
def text(fuel: Nat, pair: Array<U32> & Json.Cp, +len: U32, i: U32) -> String:
  match fuel:
    case 0n:
      SNil{}
    case 1n+k:
      match pair:
        case (_, Json.Cp{_, 0}):
          SNil{}
        case (next, Json.Cp{c, width}):
          +j = U32.add(i, width)
          SCon{Chr{c}, text(k, at(Json.pk(next, len, j), len, j), len, j)}

def unicode(bytes: Bytes.Bytes) -> String:
  Bytes.Bytes{+len, buf} = bytes
  text(U32.to_nat(len), at(Bytes.peek(buf, 0), len, 0), len, 0)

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

def quote(value: String) -> String:
  unicode(Json.encode.bytes(Json.Str{Json.utf8(value)}))

# Validate stored JSON before it enters the envelope.
def encode(response: Response) -> String:
  match response:
    case Success{command, object}:
      "{\"version\":1,\"ok\":true,\"command\":" ++ quote(command) ++ ",\"result\":" ++ object ++ "}"
    case Failure{command, code, message}:
      "{\"version\":1,\"ok\":false,\"command\":" ++ quote(command) ++ ",\"error\":{\"code\":" ++ quote(code) ++ ",\"message\":" ++ quote(message) ++ "}}"

def fail(-A: Type, command: String, code: String, message: String) -> IO(A):
  do IO<A>:
    IO.print(encode(Failure{command, code, message}))
    R => k => Exit{1}

def no_plan(-A: Type, command: String, id: String) -> IO(A):
  fail(A, command, "no_plan", "No plan named " ++ id)

def checked(-A: Type, +command: String, result: Result<&1, &1, U32 & String, A>) -> IO(A):
  match result:
    case Done{value}:
      IO.pure(A, value)
    case Fail{(_, message)}:
      fail(A, command, "storage", message)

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
    Bool.pick(Unit -> IO(Unit), found, _ => IO.pure(Unit, Unit{}), _ => fail(Unit, command, "not_found", "No matching record"))(Unit{})
    value : String <- sql(String, command, SQL.stmt.column.text(stmt, 0))
    sql(Unit, command, SQL.stmt.finalize(stmt))
    return value

def require(ok: Bool, command: String, code: String, message: String) -> IO(Unit):
  match ok command:
    case True{} _:
      IO.pure(Unit, Unit{})
    case False{} "":
      IO.die(Unit, 1, message)
    case False{} cmd:
      fail(Unit, cmd, code, message)

def present(~get: U32 -> String -> String -> List<&2, String> -> IO(String), +db: U32, +cmd: String, +table: String, clause: String, values: List<&2, String>) -> IO(Bool):
  do IO<Bool>:
    exists : String <- get(db, cmd, "SELECT CAST(EXISTS(SELECT 1 FROM sqlite_master WHERE type='table' AND name=?) AS TEXT)", [table])
    row : String <- Bool.pick(Unit -> IO(String), String.eq(exists, "1"), _ => get(db, cmd, "SELECT CAST(EXISTS(SELECT 1 FROM " ++ table ++ " WHERE " ++ clause ++ ") AS TEXT)", values), _ => IO.pure(String, "0"))(Unit{})
    return String.eq(row, "1")

def source(sync: String) -> String & String:
  match sync:
    case "evm-sync": ("'eth','hype'", "evm_accounts")
    case "sol-sync": ("'sol'", "sol_accounts")
    case "hyper-sync": ("'hype'", "hyper_snapshots")
    case "sol-token": ("'sol'", "spl")
    case "evm-token": ("'eth','hype'", "erc20")
    case _: ("'btc'", "checkpoints")

def check_snapshot(~get: U32 -> String -> String -> List<&2, String> -> IO(String), +db: U32, +cmd: String, +name: String, sync: String, pair: String & String) -> IO(Unit):
  (chains, table) = pair
  do IO<Unit>:
    +profile : String <- get(db, cmd, "SELECT coalesce((SELECT CASE WHEN chain='base' THEN 'base' WHEN chain IN (" ++ chains ++ ") THEN '1' END FROM profiles WHERE name=?),'0')", [name])
    require(Bool.not(String.eq(profile, "base")), cmd, "unsupported", I.unsupported())
    require(String.eq(profile, "1"), cmd, "not_found", "No public profile named " ++ name)
    saved : Bool <- present(~get, db, cmd, table, "name=?", [name])
    require(saved, cmd, "no_snapshot", "No synced snapshot for " ++ name ++ ". Run " ++ sync ++ " first")

def snapshot(~get: U32 -> String -> String -> List<&2, String> -> IO(String), db: U32, cmd: String, name: String, +sync: String) -> IO(Unit):
  check_snapshot(~get, db, cmd, name, sync, source(sync))

def execute(+db: U32, +command: String, statement: String) -> IO(Unit):
  do IO<Unit>:
    +stmt : U32 <- sql(U32, command, SQL.stmt.prepare(db, statement))
    _ : Bool <- sql(Bool, command, SQL.stmt.step(stmt))
    sql(Unit, command, SQL.stmt.finalize(stmt))

def open(+file: String, +command: String) -> IO(U32):
  do IO<U32>:
    f : File <- sql(File, command, File.open(file, "r"))
    File.close(f)
    +db : U32 <- sql(U32, command, SQL.db.open(file))
    execute(db, command, "PRAGMA query_only=ON")
    execute(db, command, "BEGIN")
    return db
