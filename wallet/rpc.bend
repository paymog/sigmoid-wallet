import Base
import ./core.bend as Core
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def loopback(+port: String) -> IO(Core.Node):
  do IO<Core.Node>:
    +n : U32 <- Input.require(U32, U32.read(port), "Invalid RPC port")
    Input.check(U32.is_lt(0, n) && U32.is_le(n, 65535) && String.eq(U32.show(n), port), "Invalid RPC port")
    return Core.Node{"http://127.0.0.1:" ++ port ++ "/", ""}

def require(reply: Core.Reply) -> IO(Json.Val):
  match reply:
    case Done{value}:
      IO.pure(Json.Val, value)
    case Fail{Core.Rejected{}}:
      IO.die(Json.Val, 1, "RPC rejected request")
    case Fail{_}:
      IO.die(Json.Val, 1, "Missing or invalid RPC response")

def get(node: Core.Node, method: String, params: List<&1, Json.Val>) -> IO(Json.Val):
  do IO<Json.Val>:
    result : Core.Reply <- Core.request(node, method, params, 10)
    require(result)

def json(v: Json.Val) -> String:
  Bytes.to_string(Json.encode.bytes(v))
