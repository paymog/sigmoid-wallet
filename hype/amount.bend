import Base
import bend-kit-int@0.2.0.0/int.bend as Int

def digits(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(U32.is_lt(U32.sub(c, 48), 10), digits(t))

def amount_parts(+whole: String, +frac: String, has_frac: Bool) -> Maybe<&2, Int.U64>:
  +places = String.length(frac)
  valid = Bool.not(String.is_empty(whole)) && (String.eq(whole, "0") || Bool.not(String.starts_with(whole, "0"))) &&
    (Bool.not(has_frac) || Nat.is_gt(places, 0n)) && digits(whole) && digits(frac)
  Bool.pick(Unit -> Maybe<&2, Int.U64>, Nat.is_le(places, 8n) && valid,
    _ => Int.U64.read(whole ++ frac ++ String.repeat("0", Nat.sub(8n, places))), _ => None{})(Unit{})

def parts(xs: List<&2, String>) -> Maybe<&2, Int.U64>:
  match xs:
    case [whole]:
      amount_parts(whole, "", False{})
    case [whole, frac]:
      amount_parts(whole, frac, True{})
    case _:
      None{}

def decode(text: String) -> Maybe<&2, Int.U64>:
  parts(String.split(text, '.'))

def error() -> String:
  "Expected a HYPE amount in range with at most eight decimal places"

def checked(parsed: Maybe<&2, Int.U64>) -> IO(Int.U64):
  match parsed:
    case None{}:
      IO.die(Int.U64, 1, error())
    case Some{amount}:
      IO.pure(Int.U64, amount)

def parse(text: String) -> IO(Int.U64):
  checked(decode(text))

def spendable(total: Maybe<&2, Int.U64>, hold: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  match total hold:
    case Some{+t} Some{+h}:
      Bool.pick(Maybe<&2, Int.U64>, Int.U64.is_le(h, t), Some{Int.U64.sub(t, h)}, None{})
    case _ _:
      None{}

def admits(amount: Maybe<&2, Int.U64>, funds: Maybe<&2, Int.U64>) -> Bool:
  match amount funds:
    case Some{+units} Some{balance}:
      Bool.not(Int.U64.is_zero(units)) && Int.U64.is_le(units, balance)
    case _ _:
      False{}
