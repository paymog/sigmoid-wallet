import Base
import ./core.bend as Core
import ./fee.bend as Fee
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def amount(value: Json.Val) -> IO(Nat):
  match value:
    case Json.Num{b}:
      Input.require(Nat, Fee.sat_kvb(Bytes.to_string(b)), "Invalid BTC/kvB rate")
    case _:
      IO.die(Nat, 1, "Expected a numeric BTC/kvB rate")

def estimate(value: Maybe<&1, Json.Val>) -> IO(Nat):
  match value:
    case Some{v}:
      do IO<Nat>:
        +rate : Nat <- amount(v)
        Input.check(Nat.is_lt(0n, rate), "Invalid zero estimate")
        return Fee.sat_vb(rate)
    case None{}:
      IO.die(Nat, 1, "No fee estimate. Supply --rate in sat/vB")

def rate(mode: String, +text: String, node: Core.Node) -> IO(Nat):
  match mode:
    case "--rate":
      do IO<Nat>:
        +n : Nat <- Input.require(Nat, Nat.read(text), "Expected integer sat/vB")
        Input.check(Nat.is_lt(0n, n) && Nat.is_le(n, 4294967295n) && String.eq(Nat.show(n), text), "Invalid sat/vB rate")
        return n
    case "--blocks":
      do IO<Nat>:
        +target : Nat <- Input.require(Nat, Nat.read(text), "Expected a block target")
        Input.check(Nat.is_le(1n, target) && Nat.is_le(target, 1008n) && String.eq(Nat.show(target), text), "Use 1 to 1008 blocks")
        reply : Core.Reply <- Core.call(node, "estimatesmartfee", [Json.Num{Bytes.from_string(text)}])
        result : Json.Val <- Core.require(reply)
        estimate(Json.get(result, "feerate"))
    case _:
      IO.die(Nat, 2, "Use --blocks TARGET or --rate SAT_PER_VB")

type Policy is Data:
  Policy{mempool: Nat, relay: Nat}

def field(pool: Bool, minimum: Bool, value: Json.Val, mempool: Maybe<&2, Nat>, relay: Maybe<&2, Nat>, next: Maybe<&2, Nat> -> Maybe<&2, Nat> -> IO(Policy)) -> IO(Policy):
  match pool minimum:
    case True{} _:
      do IO<Policy>:
        n : Nat <- amount(value)
        next(Some{n}, relay)
    case _ True{}:
      do IO<Policy>:
        n : Nat <- amount(value)
        next(mempool, Some{n})
    case _ _:
      next(mempool, relay)

def fields(xs: List<&1, Bytes.Bytes & Json.Val>, mempool: Maybe<&2, Nat>, relay: Maybe<&2, Nat>) -> IO(Policy):
  match xs:
    case Nil{}:
      do IO<Policy>:
        m : Nat <- Input.require(Nat, mempool, "Missing mempool minimum")
        r : Nat <- Input.require(Nat, relay, "Missing relay minimum")
        return Policy{m, r}
    case Con{(key, value), rest}:
      +name = Bytes.to_string(key)
      field(String.eq(name, "mempoolminfee"), String.eq(name, "minrelaytxfee"), value, mempool, relay, m => r => fields(rest, m, r))

def policy(result: Json.Val) -> IO(Policy):
  match result:
    case Json.Obj{xs}:
      fields(xs, None{}, None{})
    case _:
      IO.die(Policy, 1, "Invalid mempool policy")

def check(p: Policy, +n: Nat) -> IO(Unit):
  Policy{m, r} = p
  Input.check(Nat.is_le(Fee.sat_vb(m), n) && Nat.is_le(Fee.sat_vb(r), n), "Rate below mempool or relay minimum")

def show(p: Policy, +n: Nat) -> IO(Unit):
  Policy{+m, +r} = p
  do IO<Unit>:
    check(Policy{m, r}, n)
    IO.print("Rate: " ++ Nat.show(n) ++ " sat/vB\nMempool minimum: " ++ Nat.show(m) ++ " sat/kvB\nRelay minimum: " ++ Nat.show(r) ++ " sat/kvB")

def run(network: String, port: String, path: String, mode: String, text: String) -> IO(Unit):
  do IO<Unit>:
    +node : Core.Node <- Core.connect(network, port, path)
    n : Nat <- rate(mode, text, node)
    reply : Core.Reply <- Core.call(node, "getmempoolinfo", [])
    result : Json.Val <- Core.require(reply)
    p : Policy <- policy(result)
    show(p, n)
