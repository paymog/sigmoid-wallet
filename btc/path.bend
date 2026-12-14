import Base
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/address.bend as Addr

def coin_type(net: Addr.Network) -> Nat:
  match net:
    case Addr.Main{}:
      0n
    case _:
      1n

def suffix(steps: List<&2, Bip.Step>, account: Bool) -> Bool:
  match steps account:
    case Nil{} True{}:
      True{}
    case Con{Bip.Step{+branch, False{}}, Con{Bip.Step{+index, False{}}, Nil{}}} False{}:
      Bool.and(Nat.is_le(branch, 1n), Nat.is_lt(index, 2147483648n))
    case _ _:
      False{}

def kind(steps: List<&2, Bip.Step>, account: Bool, net: Addr.Network) -> Maybe<&2, Bool>:
  match steps:
    case Con{Bip.Step{+purpose, True{}}, Con{Bip.Step{+coin, True{}}, Con{Bip.Step{+a, True{}}, rest}}}:
      +tap = Nat.is_eq(purpose, 86n)
      +valid = Bool.and(Bool.or(tap, Nat.is_eq(purpose, 84n)), Nat.is_eq(coin, coin_type(net)))
      Bool.pick(Maybe<&2, Bool>, Bool.and(valid, Bool.and(Nat.is_lt(a, 2147483648n), suffix(rest, account))), Some{tap}, None{})
    case _:
      None{}
