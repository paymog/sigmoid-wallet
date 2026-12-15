import Base
import ./payment.bend as P
import ./select.bend as S
import ../btc/intent.bend as Intent
import ../input.bend as Input
import ../decoding.bend as Decode
import bend-kit-int@0.2.0.0/int.bend as Int

def coin(parts: List<&2, String>) -> IO(S.Input):
  match parts:
    case [+id, +index, amount, +kind, +state]:
      do IO<S.Input>:
        raw : Decode.Octets <- Input.require(Decode.Octets, Decode.hex(id), "Invalid txid")
        +vout : Nat <- Input.require(Nat, Nat.read(index), "Expected output index")
        Input.check(Nat.is_eq(String.length(id), 64n) && String.eq(id, Decode.hex_encode(raw)) && String.eq(index, Nat.show(vout)) && Nat.is_le(vout, 4294967295n), "Invalid outpoint")
        Input.check(String.eq(kind, "84") || String.eq(kind, "86"), "Expected 84 or 86")
        Input.check(String.eq(state, "free") || String.eq(state, "locked") || String.eq(state, "pending"), "Unknown coin state")
        value : Int.U64 <- Input.require(Int.U64, P.sats(amount), "Invalid coin amount")
        return S.Input{id ++ ":" ++ index, value, String.eq(kind, "86"), String.eq(state, "free")}
    case _:
      IO.die(S.Input, 1, "Expected TXID:VOUT:SAT:PURPOSE:STATE")

def coins(xs: List<String>) -> IO(S.Inputs):
  match xs:
    case Nil{}:
      IO.pure(S.Inputs, [])
    case Con{head, tail}:
      do IO<S.Inputs>:
        c : S.Input <- coin(String.split(head, ':'))
        rest : S.Inputs <- coins(tail)
        return c <> rest

def points(xs: S.Inputs) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{S.Input{point, _, _, _}, tail}:
      point ++ "\n" ++ points(tail)

def show(plan: S.Plan) -> IO(Unit):
  S.Plan{inputs, fee, change} = plan
  IO.print(points(inputs) ++ "Fee: " ++ Int.U64.show(Intent.amount(fee)) ++ " sat\nChange: " ++ Int.U64.show(Intent.amount(change)) ++ " sat")

def run(args: List<String>) -> IO(Unit):
  match args:
    case network <> rate <> cap <> +purpose <> address <> amount <> rest:
      do IO<Unit>:
        Input.check(String.eq(purpose, "84") || String.eq(purpose, "86"), "Expected change purpose 84 or 86")
        payment : P.Payment <- Input.require(P.Payment, P.parse([address, amount], network, rate, cap, 0n, 1n), "Invalid payment")
        available : S.Inputs <- coins(rest)
        plan : S.Plan <- Input.require(S.Plan, S.select(available, payment, String.eq(purpose, "86")), "No selection within budget")
        show(plan)
    case _:
      IO.die(Unit, 2, "Expected NETWORK RATE CAP CHANGE_PURPOSE ADDRESS BTC COINS...")
