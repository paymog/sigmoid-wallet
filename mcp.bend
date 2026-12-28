import Base
import ./wallet/mcp-scope.bend as M
import ./wallet/result.bend as R
import ./wallet/saved-read.bend as View
import ./wallet/queries.bend as Q
import ./wallet/plan.bend as Plan
import ./wallet/outcome.bend as Outcome
import bend-kit-json@0.7.3.3/json.bend as J
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def mcp.chunk() -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./wallet/mcp.c"

def mcp.uri(file: String) -> IO(Result<&1, &1, U32 & String, String>):
  import "./wallet/mcp.c"

def mcp.worker() -> IO(Result<&1, &1, U32 & String, U32>):
  import "./wallet/mcp.c"

def mcp.print(line: String, child: U32) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./wallet/mcp.c"

def result(id: String, body: String) -> String:
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":" ++ body ++ "}"

def send(line: String) -> IO(Unit):
  IO.try(Unit, mcp.print(line, 0))

def error(id: String, code: String, message: String) -> IO(Unit):
  send("{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"error\":{\"code\":" ++ code ++ ",\"message\":" ++ R.quote(message) ++ "}}")

def invalid(id: String) -> IO(Unit):
  error(id, "-32602", "Invalid tool or parameters")

def missing(id: String) -> IO(Unit):
  send(result(id, "{\"isError\":true,\"content\":[{\"type\":\"text\",\"text\":\"Saved data unavailable\"}]}"))

def tool(name: String, description: String, keys: String, required: String) -> String:
  "{\"name\":" ++ R.quote(name) ++ ",\"description\":" ++ R.quote(description) ++ ",\"annotations\":{\"readOnlyHint\":true,\"openWorldHint\":false},\"inputSchema\":{\"type\":\"object\",\"additionalProperties\":false,\"properties\":{" ++ keys ++ "},\"required\":[" ++ required ++ "]}}"

def tools() -> String:
  +p : String = "\"profile\":{\"type\":\"string\",\"minLength\":1,\"maxLength\":32}"
  "{\"tools\":[" ++ tool("profiles", "List allowed public profiles.", "", "") ++ "," ++
  tool("balance", "Read the saved native balance.", p, "\"profile\"") ++ "," ++
  tool("history", "Read saved activity.", p, "\"profile\"") ++ "," ++
  tool("addresses", "List saved Bitcoin receive addresses without reserving one.", p, "\"profile\"") ++ "," ++
  tool("status", "Read the saved payment outcome and last check time, not live status.", p ++ ",\"plan\":{\"type\":\"string\",\"minLength\":1,\"maxLength\":64}", "\"profile\",\"plan\"") ++ "]}"

def names(xs: M.Names, sep: String) -> String:
  match xs:
    case []: ""
    case p <> tail: sep ++ R.quote(p) ++ names(tail, ",")

def command(chain: String, btc: String) -> String:
  match chain:
    case "btc": btc
    case "sol": "sol-show"
    case "hype": "hyper-show"
    case _: "evm-show"

def account(+db: U32, schema: String, +p: String, btc: String) -> IO(String):
  do IO<String>:
    chain : String <- R.scalar(db, "balance", "SELECT chain FROM profiles WHERE name=?", [p])
    +cmd : String = command(chain, btc)
    body : String <- View.snapshot(db, cmd, p, [], String.eq(schema, "1f"))
    return R.encode(R.Success{cmd, body})

def owner(saved: Plan.Saved) -> String:
  Plan.Saved{_, p, _, _, _, _, _} = saved
  p

def read(call: M.Call, +db: U32, schema: String) -> IO(String):
  match call:
    case M.Listing{grant}:
      do IO<String>:
        body : String <- R.scalar(db, "list", Q.profiles("WHERE p.name IN (SELECT value FROM json_each(?))"), ["[" ++ names(grant, "") ++ "]"])
        return R.encode(R.Success{"list", body})
    case M.Account{p, M.Funds{}}: account(db, schema, p, "balance")
    case M.Account{p, M.Activity{}}: account(db, schema, p, "history")
    case M.Account{p, M.Receive{}}:
      do IO<String>:
        body : String <- View.addresses(db, p)
        return R.encode(R.Success{"addresses", body})
    case M.Payment{p, +plan}:
      do IO<String>:
        +saved : Plan.Saved <- Plan.load(db, "outcome", plan)
        R.require(String.eq(p, owner(saved)), "outcome", "not_found", "No payment")
        body : String <- Outcome.outcome(db, plan, saved)
        return R.encode(R.Success{"outcome", body})

def success(value: Maybe<&1, J.Val>, id: String, +body: String) -> IO(Unit):
  match value:
    case Some{J.Obj{_}}:
      IO.try(Unit, mcp.print(result(id, "{\"content\":[{\"type\":\"text\",\"text\":" ++ R.quote(body) ++ "}],\"structuredContent\":" ++ body ++ "}"), 1))
    case _: IO.die(Unit, 1, "Invalid result")

def worker(role: U32, id: String, file: String, call: M.Call) -> IO(Unit):
  match role:
    case 0:
      do IO<Unit>:
        uri : String <- R.sql(String, "mcp", mcp.uri(file))
        +db : U32 <- R.sql(U32, "mcp", SQL.db.open(uri))
        R.execute(db, "mcp", "PRAGMA query_only=ON")
        R.execute(db, "mcp", "BEGIN")
        +schema : String <- View.version(db, "mcp")
        R.require(String.eq(schema, "1") || String.eq(schema, "1f"), "mcp", "storage", "Unknown schema")
        +body : String <- read(call, db, schema)
        R.sql(Unit, "mcp", SQL.db.close(db))
        R.require(Nat.is_le(String.length(body), U32.to_nat(32768)), "mcp", "size", "Result too large")
        success(J.parse.strict.bytes(J.utf8(body), 32), id, body)
    case 1: IO.pure(Unit, Unit{})
    case _: missing(id)

def execute(decision: M.Decision, id: String, file: String) -> IO(Unit):
  match decision:
    case M.Invalid{}: invalid(id)
    case M.Missing{}: missing(id)
    case M.Allow{call}:
      do IO<Unit>:
        role : U32 <- IO.try(U32, mcp.worker())
        worker(role, id, file, call)

def initialize(version: M.Value, caps: M.Value, client: M.Value, id: String) -> IO(Unit):
  match version caps client:
    case M.Str{_} M.Obj{_} M.Obj{_}:
      send(result(id, "{\"protocolVersion\":\"2025-11-25\",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"sigmoid-wallet\",\"version\":\"1\"}}"))
    case _ _ _: invalid(id)

def respond(method: String, params: M.Value, id: String, file: String, grant: M.Names) -> IO(Unit):
  match method params:
    case "initialize" M.Obj{+xs}: initialize(M.get(xs, "protocolVersion"), M.get(xs, "capabilities"), M.get(xs, "clientInfo"), id)
    case "initialize" _: invalid(id)
    case "ping" M.Absent{}: send(result(id, "{}"))
    case "ping" M.Obj{_}: send(result(id, "{}"))
    case "ping" _: invalid(id)
    case "tools/list" M.Absent{}: send(result(id, tools()))
    case "tools/list" M.Obj{_}: send(result(id, tools()))
    case "tools/list" _: invalid(id)
    case "tools/call" M.Obj{+xs}: execute(M.call(M.get(xs, "name"), M.get(xs, "arguments"), grant), id, file)
    case "tools/call" _: invalid(id)
    case _ _: error(id, "-32601", "Method not found")

def request(version: M.Value, method: M.Value, id: M.Value, params: M.Value, file: String, grant: M.Names) -> IO(Unit):
  match version method id:
    case M.Str{"2.0"} M.Str{m} M.Str{s}: respond(m, params, R.quote(s), file, grant)
    case M.Str{"2.0"} M.Str{m} M.Num{n}: respond(m, params, n, file, grant)
    case M.Str{"2.0"} M.Str{_} M.Absent{}: IO.pure(Unit, Unit{})
    case _ _ _: error("null", "-32600", "Invalid request")

def fields(~convert: J.Val -> M.Value, xs: List<&1, Bytes.Bytes & J.Val>) -> List<&2, M.Value>:
  match xs:
    case []: []
    case (k, v) <> rest: M.Field{R.unicode(k), convert(v)} <> fields(~convert, rest)

def decode(~child: J.Val -> M.Value, v: J.Val) -> M.Value:
  match v:
    case J.Obj{xs}: M.Obj{fields(~child, xs)}
    case J.Str{s}: M.Str{R.unicode(s)}
    case J.Num{n}: M.Num{Bytes.to_string(n)}
    case _: M.Other{}

def parameter(value: Maybe<&1, J.Val>) -> M.Value:
  match value:
    case None{}: M.Other{}
    case Some{v}: decode(~(p => decode(~(a => decode(~(_ => M.Other{}), a)), p)), v)

def envelope(xs: List<&2, M.Value>, +seen: M.Names) -> Bool:
  match xs:
    case []: True{}
    case M.Field{+key, _} <> tail: Bool.not(M.member(key, seen)) && envelope(tail, key <> seen)
    case _: False{}

def parsed(value: Maybe<&1, J.Val>, file: String, grant: M.Names) -> IO(Unit):
  match value:
    case None{}: error("null", "-32700", "Parse error")
    case Some{J.Obj{xs}}:
      +obj = fields(~(v => parameter(J.unique.parsed(Some{v}))), xs)
      Bool.pick(Unit -> IO(Unit), envelope(obj, []),
        _ => request(M.get(obj, "jsonrpc"), M.get(obj, "method"), M.get(obj, "id"), M.get(obj, "params"), file, grant),
        _ => error("null", "-32600", "Invalid request"))(Unit{})
    case _: error("null", "-32600", "Invalid request")

def lines(xs: M.Names, +file: String, +grant: M.Names) -> IO(Unit):
  match xs:
    case []: IO.pure(Unit, Unit{})
    case line <> rest:
      do IO<Unit>:
        parsed(J.parse.strict.bytes(Bytes.from_string(line), 16), file, grant)
        lines(rest, file, grant)

def chunk(pair: U32 & Array<U32>) -> String:
  (n, a) = pair
  Bytes.to_string(Bytes.Bytes{n, a})

def flush(state: M.Stream, file: String, grant: M.Names) -> IO(M.Stream):
  M.Stream{n, rev, batch} = state
  do IO<M.Stream>:
    lines(List.reverse(&2, String, batch), file, grant)
    return M.Stream{n, rev, []}

def loop(fuel: Nat, +file: String, +grant: M.Names, state: M.Stream) -> IO(Unit):
  match fuel:
    case 0n: IO.pure(Unit, Unit{})
    case 1n+k:
      do IO<Unit>:
        pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, mcp.chunk())
        +s : String = chunk(pair)
        next : M.Stream <- flush(M.feed(s, state), file, grant)
        Bool.pick(Unit -> IO(Unit), String.is_empty(s), _ => IO.pure(Unit, Unit{}), _ => loop(k, file, grant, next))(Unit{})

def profiles(xs: List<String>, grant: M.Names, file: String) -> IO(Unit):
  match xs grant:
    case Nil{} Con{p, rest}: loop(U32.to_nat(4294967295), file, p <> rest, M.Stream{M.limit(), "", []})
    case "--profile" <> +p <> tail names:
      do IO<Unit>:
        R.require(R.public(p, 32n), "", "usage", "Invalid profile")
        profiles(tail, p <> names, file)
    case _ _: IO.die(Unit, 2, "Expected --profile NAME [--profile NAME ...]")

def usage() -> String:
  "Usage: sigmoid-mcp DB --profile NAME [--profile NAME ...]\nRead saved profiles, balances, history, addresses and payment status over MCP stdio."

def run(xs: List<String>) -> IO(Unit):
  match xs:
    case [_, "--help"]: IO.print(usage())
    case _ <> +file <> rest:
      do IO<Unit>:
        R.require(Bool.not(String.eq(file, "") || String.eq(file, ":memory:")), "", "usage", usage())
        profiles(rest, [], file)
    case _: IO.die(Unit, 2, usage())

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    run(xs)
