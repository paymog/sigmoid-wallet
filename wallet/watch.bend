import Base
import ./core.bend as Core
import ./profile.bend as Profile
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def number(n: Nat) -> Json.Val:
  Json.Num{Bytes.from_string(Nat.show(n))}

def string(s: String) -> Json.Val:
  Json.Str{Json.utf8(s)}

def get(node: Core.Node, method: String, params: List<&1, Json.Val>) -> IO(Json.Val):
  do IO<Json.Val>:
    reply : Core.Reply <- Core.call(node, method, params)
    Core.require(reply)

def flag(m: Maybe<&1, Json.Val>, +want: Bool, why: String) -> IO(Unit):
  match m:
    case Some{Json.Flag{on}}:
      Input.check(Bool.pick(Bool, on, want, Bool.not(want)), why)
    case _:
      IO.die(Unit, 1, "Missing Bitcoin Core status flag")

def text(v: Json.Val) -> IO(String):
  match v:
    case Json.Str{b}:
      IO.pure(String, Bytes.to_string(b))
    case _:
      IO.die(String, 1, "Invalid Bitcoin Core string")

def tip(node: Core.Node) -> IO(String):
  do IO<String>:
    hash : Json.Val <- get(node, "getbestblockhash", [])
    text(hash)

def status(+node: Core.Node, field: String, want: Bool, why: String) -> IO(Unit):
  do IO<Unit>:
    info : Json.Val <- get(node, "getwalletinfo", [])
    flag(Json.get(info, field), want, why)

def wallet(node: Core.Node, +name: String) -> IO(Core.Node):
  Core.Node{+url, +auth} = node
  do IO<Core.Node>:
    Input.check(Profile.name_ok(name) && Nat.is_lt(0n, String.length(name)) && Nat.is_le(String.length(name), 32n), "Invalid Core wallet name")
    synced : Json.Val <- get(Core.Node{url, auth}, "getblockchaininfo", [])
    flag(Json.get(synced, "initialblockdownload"), False{}, "Incomplete history: node still syncing")
    +target : Core.Node = Core.Node{url ++ "wallet/" ++ name, auth}
    status(target, "private_keys_enabled", False{}, "Expected watch-only Core wallet")
    status(target, "descriptors", True{}, "Expected a Core descriptor wallet")
    status(target, "scanning", False{}, "Incomplete history: scan in progress")
    return target

def failed(message: Maybe<&1, Json.Val>) -> IO(Unit):
  match message:
    case Some{Json.Str{b}}:
      do IO<Unit>:
        Input.check(Bool.not(String.contains(Bytes.to_string(b), "pruning")), "Incomplete history: Core may have pruned blocks needed for this birthday. Use a later birthday only if correct, or use an unpruned node.")
        IO.die(Unit, 1, "Incomplete history: descriptor scan failed")
    case _:
      IO.die(Unit, 1, "Incomplete history: descriptor scan failed")

def field(key: String, value: Json.Val, success: Maybe<&1, Json.Val>, next: Maybe<&1, Json.Val> -> IO(Unit)) -> IO(Unit):
  match key:
    case "error":
      failed(Json.get(value, "message"))
    case "success":
      next(Some{value})
    case _:
      next(success)

def outcome(fields: List<&1, Bytes.Bytes & Json.Val>, success: Maybe<&1, Json.Val>) -> IO(Unit):
  match fields:
    case Nil{}:
      flag(success, True{}, "Incomplete history: descriptor scan failed")
    case Con{(key, value), rest}:
      field(Bytes.to_string(key), value, success, result => outcome(rest, result))

def imported(result: Json.Val) -> IO(Unit):
  match result:
    case Json.Arr{[Json.Obj{fields}]}:
      outcome(fields, None{})
    case _:
      IO.die(Unit, 1, "Incomplete history: invalid import result")

def range(m: Maybe<&1, Json.Val>) -> IO(Nat):
  match m:
    case Some{Json.Arr{[_, Json.Num{end}]}}:
      Input.require(Nat, Nat.read(Bytes.to_string(end)), "Invalid descriptor range")
    case None{}:
      IO.pure(Nat, 0n)
    case _:
      IO.die(Nat, 1, "Invalid descriptor range")

def maximum(items: List<&1, Json.Val>, +end: Nat) -> IO(Nat):
  match items:
    case Nil{}:
      IO.pure(Nat, end)
    case Con{item, rest}:
      do IO<Nat>:
        +high : Nat <- range(Json.get(item, "range"))
        maximum(rest, Bool.pick(Nat, Nat.is_lt(end, high), high, end))

def ranges(result: Maybe<&1, Json.Val>, end: Nat) -> IO(Nat):
  match result:
    case Some{Json.Arr{items}}:
      maximum(items, end)
    case _:
      IO.die(Nat, 1, "Missing descriptor ranges")

def extend(node: Core.Node, desc: String, birthday: Nat, end: Nat) -> IO(Unit):
  spec : Json.Val = Json.Obj{[(Json.utf8("desc"), string(desc)), (Json.utf8("timestamp"), number(birthday)), (Json.utf8("range"), Json.Arr{[number(0n), number(end)]})]}
  do IO<Unit>:
    reply : Core.Reply <- Core.request(node, "importdescriptors", [Json.Arr{[spec]}], 7200)
    result : Json.Val <- Core.require(reply)
    imported(result)

# Core can extend a range during a rescan and rejects a later import that shrinks it.
def ensure(+node: Core.Node, desc: String, birthday: Nat, end: Nat) -> IO(Nat):
  do IO<Nat>:
    listed : Json.Val <- get(node, "listdescriptors", [])
    +high : Nat <- ranges(Json.get(listed, "descriptors"), Nat.sub(end, 1n))
    extend(node, desc, birthday, high)
    return 1n+high

def nonzero(s: String) -> Bool:
  match s:
    case SNil{}:
      False{}
    case SCon{'0', tail}:
      nonzero(tail)
    case SCon{'.', tail}:
      nonzero(tail)
    case _:
      True{}

def seen(value: Json.Val) -> IO(Bool):
  match value:
    case Json.Num{n}:
      IO.pure(Bool, nonzero(Bytes.to_string(n)))
    case _:
      IO.die(Bool, 1, "Invalid received amount")

def used(node: Core.Node, address: String) -> IO(Bool):
  do IO<Bool>:
    value : Json.Val <- get(node, "getreceivedbyaddress", [string(address), number(0n), Json.Flag{True{}}])
    seen(value)
