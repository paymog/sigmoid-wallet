import Base
import ./wallet/mcp-scope.bend as M
import ./wallet/mcp-args.bend as Args
import ./wallet/result.bend as R
import ./wallet/saved-read.bend as View
import ./wallet/queries.bend as Q
import ./wallet/plan.bend as Plan
import ./wallet/outcome.bend as Outcome
import ./wallet/mcp-preview.bend as Preview
import ./wallet/store.bend as Store
import ./input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as J
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def mcp.chunk() -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./wallet/mcp.c"

def mcp.uri(file: String) -> IO(Result<&1, &1, U32 & String, String>):
  import "./wallet/mcp.c"

type Config is Data:
  Config{file: String, nodes: M.Nodes}

def mcp.copy() -> IO(Result<&1, &1, U32 & String, String>):
  import "./wallet/mcp.c"

def mcp.worker(preview: U32) -> IO(Result<&1, &1, U32 & String, U32>):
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

def refused(id: String, code: String, reason: String, child: U32) -> IO(Unit):
  +body = R.encode(R.Failure{"preview",code,reason ++ ". Nothing was reserved or saved."})
  IO.try(Unit,mcp.print(result(id, "{\"isError\":true,\"content\":[{\"type\":\"text\",\"text\":" ++ R.quote(body) ++ "}],\"structuredContent\":" ++ body ++ "}"),child))

def missing(id: String) -> IO(Unit):
  send(result(id, "{\"isError\":true,\"content\":[{\"type\":\"text\",\"text\":\"Saved data unavailable\"}]}"))

def tool(+name: String, description: String, keys: String, required: String) -> String:
  live = Bool.pick(String,String.eq(name,"preview_payment") || String.eq(name,"simulate_plan"),"true","false")
  "{\"name\":" ++ R.quote(name) ++ ",\"description\":" ++ R.quote(description) ++ ",\"annotations\":{\"readOnlyHint\":true,\"openWorldHint\":" ++ live ++ "},\"inputSchema\":{\"type\":\"object\",\"additionalProperties\":false,\"properties\":{" ++ keys ++ "},\"required\":[" ++ required ++ "]}}"

def quantities(xs: M.Names) -> String:
  match xs:
    case []: ""
    case k <> t: "," ++ R.quote(k) ++ ":{\"type\":\"string\",\"pattern\":\"^(0|[1-9][0-9]{0,77})$\"}" ++ quantities(t)

def tools() -> String:
  +p : String = "\"profile\":{\"type\":\"string\",\"minLength\":1,\"maxLength\":32}"
  +plan = p ++ ",\"plan\":{\"type\":\"string\",\"minLength\":1,\"maxLength\":64}"
  keys = p ++ ",\"kind\":{\"enum\":[\"bitcoin\",\"evm\",\"erc20\",\"sol\",\"spl\",\"hypercore\"]},\"asset\":{\"type\":\"string\",\"maxLength\":64},\"to\":{\"type\":\"string\",\"maxLength\":128}" ++ quantities(["amount","rate","fee_cap","priority","max_fee_per_gas","gas_budget","compute_unit_limit","compute_unit_price"])
  "{\"tools\":[" ++ tool("profiles", "List allowed public profiles.", "", "") ++ "," ++
  tool("balance", "Read the saved native balance.", p, "\"profile\"") ++ "," ++
  tool("history", "Read saved activity.", p, "\"profile\"") ++ "," ++
  tool("addresses", "List saved Bitcoin receive addresses without reserving one.", p, "\"profile\"") ++ "," ++
  tool("status", "Read the saved payment outcome and last check time, not live status.", plan, "\"profile\",\"plan\"") ++ "," ++
  tool("simulate_plan","Simulate a saved EVM or Solana plan without saving the result.",plan,"\"profile\",\"plan\"") ++ "," ++
  tool("preview_payment","Preview only. Use decimal strings in base units. Bitcoin: rate in sat/vB and fee_cap. EVM: priority, max_fee_per_gas, gas_budget in wei. Solana: fee_cap in lamports, optional compute_unit_limit and compute_unit_price in micro-lamports together. ERC-20 and SPL require asset ID. HyperCore: 10^-8 HYPE. Bitcoin and HyperCore have no simulation.",keys,"\"profile\",\"kind\",\"to\",\"amount\"") ++ "]}"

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

def preview(call: M.Call) -> U32:
  match call:
    case M.Evaluate{_,_}: 1
    case M.Payment{_,_,True{}}: 1
    case _: 0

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
    case M.Payment{p, +plan, False{}}:
      do IO<String>:
        +saved : Plan.Saved <- Plan.load(db, "outcome", plan)
        R.require(String.eq(p, Preview.owner(saved)), "outcome", "not_found", "No payment")
        body : String <- Outcome.outcome(db, plan, saved)
        return R.encode(R.Success{"outcome", body})
    case _: IO.die(String,1,"Not a saved read")

def success(value: Maybe<&1, J.Val>, id: String, +body: String) -> IO(Unit):
  match value:
    case Some{J.Obj{_}}:
      IO.try(Unit, mcp.print(result(id, "{\"content\":[{\"type\":\"text\",\"text\":" ++ R.quote(body) ++ "}],\"structuredContent\":" ++ body ++ "}"), 1))
    case _: IO.die(Unit, 1, "Invalid result")

def reply(id: String, +body: String) -> IO(Unit):
  do IO<Unit>:
    R.require(Nat.is_le(String.length(body), U32.to_nat(32768)), "mcp", "size", "Result too large")
    success(J.parse.strict.bytes(J.utf8(body), 32), id, body)

def contact(node: Maybe<&2,M.Endpoint>, +db: U32, id: String, profile: String, request: +Either<M.Intent,String>) -> IO(Unit):
  match node:
    case None{}: refused(id,"unsupported","No node granted for this profile",1)
    case Some{endpoint}:
      do IO<Unit>:
        dir : String <- IO.try(String,mcp.copy())
        +path : String = dir ++ "/wallet"
        Store.execute(db,"VACUUM INTO ?",[path])
        R.sql(Unit,"mcp",SQL.db.close(db))
        body : String <- Preview.run(path,profile,endpoint,request)
        reply(id,body)

def intent(found: String, i: Maybe<&2,M.Intent>, p: String, node: Maybe<&2,M.Endpoint>, db: U32, id: String) -> IO(Unit):
  match found i:
    case "1" Some{payment}: contact(node,db,id,p,Inl{payment})
    case "1" None{}: refused(id,"usage","Invalid payment arguments",1)
    case _ _: refused(id,"not_found","Saved data unavailable",1)

def plan(found: String, p: String, node: Maybe<&2,M.Endpoint>, db: U32, id: String, name: String) -> IO(Unit):
  match found:
    case "1": contact(node,db,id,p,Inr{name})
    case _: refused(id,"not_found","Saved data unavailable",1)

def process(call: M.Call, +db: U32, node: Maybe<&2,M.Endpoint>, id: String) -> IO(Unit):
  match call:
    case M.Evaluate{+p,args}:
      do IO<Unit>:
        found : String <- R.scalar(db,"preview","SELECT CAST(count(*) AS TEXT) FROM profiles WHERE name=?",[p])
        intent(found,Args.parse(args),p,node,db,id)
    case M.Payment{+p,name,True{}}:
      do IO<Unit>:
        found : String <- R.scalar(db,"preview","SELECT CAST(count(*) AS TEXT) FROM profiles WHERE name=?",[p])
        plan(found,p,node,db,id,name)
    case other:
      do IO<Unit>:
        R.execute(db, "mcp", "PRAGMA query_only=ON")
        R.execute(db, "mcp", "BEGIN")
        +schema : String <- View.version(db, "mcp")
        R.require(String.eq(schema, "1") || String.eq(schema, "1f"), "mcp", "storage", "Unknown schema")
        body : String <- read(other, db, schema)
        R.sql(Unit, "mcp", SQL.db.close(db))
        reply(id,body)

def worker(role: U32, id: String, config: Config, +call: M.Call) -> IO(Unit):
  match role:
    case 0:
      Config{file,nodes} = config
      do IO<Unit>:
        uri : String <- R.sql(String, "mcp", mcp.uri(file))
        db : U32 <- R.sql(U32, "mcp", SQL.db.open(uri))
        process(call,db,M.destination(call,nodes),id)
    case 1: IO.pure(Unit, Unit{})
    case 2: missing(id)
    case 3: refused(id,"insufficient_funds","Insufficient funds or fee limit",0)
    case 4: refused(id,"wrong_network","Node network or genesis mismatch",0)
    case 5: refused(id,"fee_limit","Fee limit or rate refused",0)
    case 6: refused(id,"simulation_refused","Simulation or gas estimation refused",0)
    case 7: refused(id,"unavailable","Node unavailable or timed out",0)
    case 9: refused(id,"unsupported","No simulation for this chain",0)
    case 10: refused(id,"no_snapshot","No synced snapshot",0)
    case _: refused(id,"preparation_refused","Payment preparation or review refused",0)

def unavailable(name: M.Value, id: String) -> IO(Unit):
  match name:
    case M.Str{"preview_payment"}: refused(id,"not_found","Saved data unavailable",0)
    case M.Str{"simulate_plan"}: refused(id,"not_found","Saved data unavailable",0)
    case _: missing(id)

def execute(decision: M.Decision, id: String, file: Config, name: M.Value) -> IO(Unit):
  match decision:
    case M.Invalid{}: invalid(id)
    case M.Missing{}: unavailable(name,id)
    case M.Allow{+call}:
      do IO<Unit>:
        role : U32 <- IO.try(U32, mcp.worker(preview(call)))
        worker(role, id, file, call)

def initialize(version: M.Value, caps: M.Value, client: M.Value, id: String) -> IO(Unit):
  match version caps client:
    case M.Str{_} M.Obj{_} M.Obj{_}:
      send(result(id, "{\"protocolVersion\":\"2025-11-25\",\"capabilities\":{\"tools\":{}},\"serverInfo\":{\"name\":\"sigmoid-wallet\",\"version\":\"1\"}}"))
    case _ _ _: invalid(id)

def respond(method: String, params: M.Value, id: String, file: Config, grant: M.Names) -> IO(Unit):
  match method params:
    case "initialize" M.Obj{+xs}: initialize(M.get(xs, "protocolVersion"), M.get(xs, "capabilities"), M.get(xs, "clientInfo"), id)
    case "initialize" _: invalid(id)
    case "ping" M.Absent{}: send(result(id, "{}"))
    case "ping" M.Obj{_}: send(result(id, "{}"))
    case "ping" _: invalid(id)
    case "tools/list" M.Absent{}: send(result(id, tools()))
    case "tools/list" M.Obj{_}: send(result(id, tools()))
    case "tools/list" _: invalid(id)
    case "tools/call" M.Obj{+xs}: execute(M.call(M.get(xs, "name"), M.get(xs, "arguments"), grant), id, file, M.get(xs,"name"))
    case "tools/call" _: invalid(id)
    case _ _: error(id, "-32601", "Method not found")

def request(version: M.Value, method: M.Value, id: M.Value, params: M.Value, file: Config, grant: M.Names) -> IO(Unit):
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

def parsed(value: Maybe<&1, J.Val>, file: Config, grant: M.Names) -> IO(Unit):
  match value:
    case None{}: error("null", "-32700", "Parse error")
    case Some{J.Obj{xs}}:
      +obj = fields(~(v => parameter(J.unique.parsed(Some{v}))), xs)
      Bool.pick(Unit -> IO(Unit), envelope(obj, []),
        _ => request(M.get(obj, "jsonrpc"), M.get(obj, "method"), M.get(obj, "id"), M.get(obj, "params"), file, grant),
        _ => error("null", "-32600", "Invalid request"))(Unit{})
    case _: error("null", "-32600", "Invalid request")

def lines(xs: M.Names, +file: Config, +grant: M.Names) -> IO(Unit):
  match xs:
    case []: IO.pure(Unit, Unit{})
    case line <> rest:
      do IO<Unit>:
        parsed(J.parse.strict.bytes(Bytes.from_string(line), 16), file, grant)
        lines(rest, file, grant)

def chunk(pair: U32 & Array<U32>) -> String:
  (n, a) = pair
  Bytes.to_string(Bytes.Bytes{n, a})

def flush(state: M.Stream, file: Config, grant: M.Names) -> IO(M.Stream):
  M.Stream{n, rev, batch} = state
  do IO<M.Stream>:
    lines(List.reverse(&2, String, batch), file, grant)
    return M.Stream{n, rev, []}

def loop(fuel: Nat, +file: Config, +grant: M.Names, state: M.Stream) -> IO(Unit):
  match fuel:
    case 0n: IO.pure(Unit, Unit{})
    case 1n+k:
      do IO<Unit>:
        pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, mcp.chunk())
        +s : String = chunk(pair)
        next : M.Stream <- flush(M.feed(s, state), file, grant)
        Bool.pick(Unit -> IO(Unit), String.is_empty(s), _ => IO.pure(Unit, Unit{}), _ => loop(k, file, grant, next))(Unit{})

def endpoint(+p: String, +port: String, cookie: String, +nodes: M.Nodes) -> IO(M.Nodes):
  do IO<M.Nodes>:
    +n : U32 <- Input.require(U32,U32.read(port),"Invalid port")
    R.require(R.public(p,32n) && U32.is_lt(0,n) && U32.is_le(n,65535) && String.eq(port,U32.show(n)) && Bool.not(Maybe.is_some(&2,M.Endpoint,M.node(p,nodes))),"","usage","Invalid or duplicate node grant")
    return M.Grant{p,M.Endpoint{port,cookie},nodes}

def profiles(xs: List<String>, grant: M.Names, file: String, nodes: M.Nodes) -> IO(Unit):
  match xs grant:
    case Nil{} Con{p, rest}: loop(U32.to_nat(4294967295), Config{file,nodes}, p <> rest, M.Stream{M.limit(), "", []})
    case "--profile" <> +p <> tail names:
      do IO<Unit>:
        R.require(R.public(p, 32n), "", "usage", "Invalid profile")
        profiles(tail, p <> names, file,nodes)
    case "--node" <> p <> port <> tail names:
      do IO<Unit>:
        next : M.Nodes <- endpoint(p,port,"",nodes)
        profiles(tail,names,file,next)
    case "--bitcoin-node" <> p <> port <> cookie <> tail names:
      do IO<Unit>:
        next : M.Nodes <- endpoint(p,port,cookie,nodes)
        profiles(tail,names,file,next)
    case _ _: IO.die(Unit, 2, "Expected --profile NAME [--node NAME PORT | --bitcoin-node NAME PORT COOKIE]")

def usage() -> String:
  "Usage: sigmoid-mcp DB --profile NAME [--profile NAME ...] [--node NAME PORT | --bitcoin-node NAME PORT COOKIE] ...\nRead saved data, preview_payment or simulate_plan over MCP stdio. Node grants are loopback only."

def run(xs: List<String>) -> IO(Unit):
  match xs:
    # Matching the literal in the list duplicates the wallet branch during code generation.
    case [_,arg]:
      Bool.pick(Unit -> IO(Unit),String.eq(arg,"--help"),_ => IO.print(usage()),_ => IO.die(Unit,2,usage()))(Unit{})
    case _ <> +file <> rest:
      do IO<Unit>:
        R.require(Bool.not(String.eq(file, "") || String.eq(file, ":memory:")), "", "usage", usage())
        profiles(rest, [], file,M.End{})
    case _: IO.die(Unit, 2, usage())

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    run(xs)
