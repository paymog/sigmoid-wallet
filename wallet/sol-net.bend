import Base
import bend-kit-int@0.2.0.0/int.bend as Int

def transfer(a: Maybe<&2, Int.U64>, b: Maybe<&2, Int.U64>, units: Int.U64) -> Maybe<&2, Int.U64>:
  match a b:
    case Some{+x} Some{+y}:
      Bool.pick(Maybe<&2, Int.U64>, Int.U64.is_le(x, y) && Int.U64.is_eq(Int.U64.sub(y, x), units), Some{y}, None{})
    case _ _: None{}

def refund(after: Maybe<&2, Int.U64>, quote: Maybe<&2, Int.U64>, bound: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  do Maybe<&2, Int.U64>:
    max : Int.U64 <- bound
    +y : Int.U64 <- after
    +fee : Int.U64 <- quote
    +net : Int.U64 = Int.U64.add(y, fee)
    Bool.pick(Maybe<&2, Int.U64>, Int.U64.is_le(fee, max) && Int.U64.is_le(y, net), Some{net}, None{})

def adjust(before: Maybe<&2, Int.U64>, +net: Maybe<&2, Int.U64>, expected: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  do Maybe<&2, Int.U64>:
    units : Int.U64 <- expected
    _ : Int.U64 <- transfer(net, before, units)
    net
