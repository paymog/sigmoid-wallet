import Base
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
