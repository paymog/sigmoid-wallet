import Base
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

def quote(value: String) -> String:
  unicode(Json.encode.bytes(Json.Str{Json.utf8(value)}))

# Only fixed objects and SQLite json_object results enter the envelope as JSON.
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

def execute(+db: U32, +command: String, statement: String) -> IO(Unit):
  do IO<Unit>:
    +stmt : U32 <- sql(U32, command, SQL.stmt.prepare(db, statement))
    _ : Bool <- sql(Bool, command, SQL.stmt.step(stmt))
    sql(Unit, command, SQL.stmt.finalize(stmt))
