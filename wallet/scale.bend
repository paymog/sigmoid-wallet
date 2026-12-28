import Base
import ../hype/amount.bend as Amount
import ../amount.bend as Decimal

def scaled(+places: Nat, +whole: String, +fraction: String) -> Maybe<&2, String>:
  +n = String.length(fraction)
  ok = Bool.not(String.is_empty(whole)) && Amount.digits(whole) && Amount.digits(fraction)
  Bool.pick(Maybe<&2, String>, Nat.is_le(n, places) && ok, Some{Decimal.trim(whole ++ fraction ++ String.repeat("0", Nat.sub(places, n)))}, None{})

def parse(places: Nat, parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case [whole]: scaled(places, whole, "")
    case [whole, SCon{c, rest}]: scaled(places, whole, SCon{c, rest})
    case _: None{}
