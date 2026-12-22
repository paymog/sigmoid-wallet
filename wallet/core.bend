import Base
import bend-kit-files@0.5.0.0/files.bend as Files
import bend-kit-process@0.6.0.0/process.bend as Process
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-json@0.7.3.3/json.bend as Json
import ../input.bend as Input

type Node is Data:
  Node{url: String, auth: String}

type Error is Data:
  Auth{}
  Timeout{}
  Oversize{}
  Transport{}
  Invalid{}
  Rejected{}

def message(err: Error) -> String:
  match err:
    case Auth{}:
      "Bitcoin Core authentication failed"
    case Timeout{}:
      "Bitcoin Core timed out"
    case Oversize{}:
      "Bitcoin Core response too large"
    case Transport{}:
      "Bitcoin Core transport failed"
    case Invalid{}:
      "Invalid Bitcoin Core response"
    case Rejected{}:
      "Bitcoin Core rejected request"

def Reply() -> Type:
  Result<&1, &1, Error, Json.Val>

def response(result: Maybe<&1, Json.Val>, valid: Bool, rejected: Bool) -> Reply:
  match result valid rejected:
    case _ True{} True{}:
      Fail{Rejected{}}
    case Some{value} True{} False{}:
      Done{value}
    case _ _ _:
      Fail{Invalid{}}

def equals(v: Json.Val, expected: String) -> Bool:
  match v:
    case Json.Str{b}:
      String.eq(Bytes.to_string(b), expected)
    case _:
      False{}

def dispatch(key: String, value: Json.Val, result: Maybe<&1, Json.Val>, id: Bool, version: Bool, rejected: Bool, next: Maybe<&1, Json.Val> -> Bool -> Bool -> Bool -> Reply) -> Reply:
  match key:
    case "result":
      next(Some{value}, id, version, rejected)
    case "id":
      next(result, equals(value, "sigmoid"), version, rejected)
    case "jsonrpc":
      next(result, id, equals(value, "2.0"), rejected)
    case "error":
      next(result, id, version, True{})
    case _:
      Fail{Invalid{}}

def fields(xs: List<&1, Bytes.Bytes & Json.Val>, result: Maybe<&1, Json.Val>, id: Bool, version: Bool, rejected: Bool) -> Reply:
  match xs:
    case Nil{}:
      response(result, id && version, rejected)
    case Con{(key, value), rest}:
      dispatch(Bytes.to_string(key), value, result, id, version, rejected, r => i => v => e => fields(rest, r, i, v, e))

def parse(value: Maybe<&1, Json.Val>) -> Reply:
  match value:
    case Some{Json.Obj{xs}}:
      fields(xs, None{}, False{}, False{}, False{})
    case _:
      Fail{Invalid{}}

def decode(rpc: Bool, value: Maybe<&1, Json.Val>) -> Reply:
  match rpc:
    case True{}:
      parse(value)
    case False{}:
      response(value, True{}, False{})

def http(status: String, body: Bytes.Bytes, rpc: Bool) -> Reply:
  match status:
    case "200":
      decode(rpc, Json.parse.strict.unique.bytes(body, 32))
    case "401":
      Fail{Auth{}}
    case "403":
      Fail{Auth{}}
    case _:
      Fail{Transport{}}

def received(r: Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes>, rpc: Bool) -> Reply:
  match r:
    case Fail{(27, _)}:
      Fail{Oversize{}}
    case Fail{(60, _)}:
      Fail{Timeout{}}
    case Fail{(110, _)}:
      Fail{Timeout{}}
    case Done{(28, _, _)}:
      Fail{Timeout{}}
    case Done{(0, body, status)}:
      http(Bytes.to_string(status), body, rpc)
    case _:
      Fail{Transport{}}

def post(node: Node, request: Json.Val, +seconds: U32, rpc: Bool, history: Bool) -> IO(Reply):
  Node{url, +auth} = node
  body = Bytes.to_string(Json.encode.bytes(Json.Str{Json.encode.bytes(request)}))
  +public = String.eq(auth, "")
  config = Bool.pick(String, public, "", "header = \"" ++ auth ++ "\"\n") ++ "data-binary = " ++ body ++ "\n"
  args : List<&2, String> = ["-q", "--silent", "--noproxy", "*", "--max-time", U32.show(seconds), "--config", "-", "--header", "Content-Type: application/json", "--write-out", "%{stderr}%{http_code}", url]
  do IO<Reply>:
    reply : Result<&1, &1, U32 & String, U32 & Bytes.Bytes & Bytes.Bytes> <- Process.run.bounded("/usr/bin/curl", args, [], ".", Bytes.from_string(config), (seconds * 1000 + 1000 : U32), Bool.pick(U32, public || history, 4194304, 65536))
    return received(reply, rpc)

def request(node: Node, +method: String, params: List<&1, Json.Val>, seconds: U32) -> IO(Reply):
  request : Json.Val = Json.Obj{[(Json.utf8("jsonrpc"), Json.Str{Json.utf8("2.0")}), (Json.utf8("id"), Json.Str{Json.utf8("sigmoid")}), (Json.utf8("method"), Json.Str{Json.utf8(method)}), (Json.utf8("params"), Json.Arr{params})]}
  post(node, request, seconds, True{}, String.eq(method, "listsinceblock"))

def call(node: Node, method: String, params: List<&1, Json.Val>) -> IO(Reply):
  request(node, method, params, 30)

def require(reply: Reply) -> IO(Json.Val):
  match reply:
    case Fail{err}:
      IO.die(Json.Val, 1, message(err))
    case Done{value}:
      IO.pure(Json.Val, value)

def chain(network: String) -> IO(String & String):
  match network:
    case "mainnet":
      IO.pure(String & String, ("main", "000000000019d6689c085ae165831e934ff763ae46a2a6c172b3f1b60a8ce26f"))
    case "signet":
      IO.pure(String & String, ("signet", "00000008819873e925422c1ff0f99f7cc9bbb232af63a077a480a3633bee1ef6"))
    case "regtest":
      IO.pure(String & String, ("regtest", "0f9188f13cb7b2c71f2a335e3a4fc328bf5beb436012afca590b1a11466e2206"))
    case _:
      IO.die(String & String, 1, "Unsupported Bitcoin network")

def expect(m: Maybe<&1, Json.Val>, expected: String) -> IO(Unit):
  match m:
    case Some{v}:
      Input.check(equals(v, expected), "Wrong Bitcoin network or genesis")
    case None{}:
      IO.die(Unit, 1, message(Invalid{}))

def close(read: File & Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(Bytes.Bytes):
  (handle, got) = read
  do IO<Bytes.Bytes>:
    File.close(handle)
    IO.try(Bytes.Bytes, IO.pure(Result<&1, &1, U32 & String, Bytes.Bytes>, got))

def verify(pair: String & String, +node: Node) -> IO(Node):
  (name, genesis) = pair
  do IO<Node>:
    info : Reply <- call(node, "getblockchaininfo", [])
    value : Json.Val <- require(info)
    expect(Json.get(value, "chain"), name)
    hash : Reply <- call(node, "getblockhash", [Json.Num{Bytes.from_string("0")}])
    actual : Json.Val <- require(hash)
    expect(Some{actual}, genesis)
    return node

def connect(network: String, +port: String, path: String) -> IO(Node):
  do IO<Node>:
    pair : String & String <- chain(network)
    +n : U32 <- Input.require(U32, U32.read(port), "Invalid RPC port")
    Input.check(U32.is_lt(0, n) && U32.is_le(n, 65535) && String.eq(U32.show(n), port), "Invalid RPC port")
    file : File <- IO.try(File, File.open(path, "r"))
    read : File & Result<&1, &1, U32 & String, Bytes.Bytes> <- Files.read_bytes(file, 128)
    data : Bytes.Bytes <- close(read)
    +cookie : String = Bytes.to_string(data)
    Input.check(String.starts_with(cookie, "__cookie__:") && Nat.is_eq(String.length(cookie), 75n), "Invalid Bitcoin Core cookie")
    verify(pair, Node{"http://127.0.0.1:" ++ port ++ "/", "Authorization: Basic " ++ Bytes.to_base64(Bytes.from_string(cookie))})

def check(+network: String, port: String, path: String) -> IO(Unit):
  do IO<Unit>:
    _ : Node <- connect(network, port, path)
    IO.print("Bitcoin Core: " ++ network)
