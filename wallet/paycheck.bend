import Base
import ./payment.bend as P
import ../input.bend as Input
import bend-kit-int@0.2.0.0/int.bend as Int

def show(payment: P.Payment, wpkh: Nat, tap: Nat) -> IO(Unit):
  P.Payment{outputs, total, rate, _} = payment
  +units = P.weight(wpkh, tap, outputs)
  IO.print("Recipients: " ++ Int.U64.show(total) ++ " sat\nMaximum weight: " ++ Nat.show(units) ++ " WU\nBudgeted fee: " ++ Int.U64.show(P.cost(rate, units)) ++ " sat")

def check(network: String, rate: String, cap: String, a: String, b: String, args: List<String>) -> IO(Unit):
  do IO<Unit>:
    +wpkh : Nat <- Input.require(Nat, Nat.read(a), "Expected P2WPKH input count")
    +tap : Nat <- Input.require(Nat, Nat.read(b), "Expected P2TR input count")
    Input.check(Nat.is_le(wpkh, 1731n) && Nat.is_le(tap, 1731n) && Nat.is_lt(0n, Nat.add(wpkh, tap)), "Invalid input counts")
    payment : P.Payment <- Input.require(P.Payment, P.parse(args, network, rate, cap, wpkh, tap), "Invalid recipient, amount, dust, weight or fee limit")
    show(payment, wpkh, tap)

def run(args: List<String>) -> IO(Unit):
  match args:
    case network <> rate <> cap <> a <> b <> rest:
      check(network, rate, cap, a, b, rest)
    case _:
      IO.die(Unit, 2, "Expected NETWORK SAT_PER_VB MAX_FEE_SAT WPKH_INPUTS TAPROOT_INPUTS ADDRESS BTC [ADDRESS BTC ...]")
