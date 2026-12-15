import Base
import ../input.bend as Input
import bend-kit-int@0.2.0.0/int.bend as Int

def digits(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(U32.is_lt(U32.sub(c, 48), 10), digits(t))

def amount_parts(+whole: String, +frac: String, has_frac: Bool) -> IO(Int.U64):
  do IO<Int.U64>:
    +places : Nat = String.length(frac)
    Input.check(Bool.not(String.is_empty(whole)), "Missing whole part of HYPE amount")
    Input.check(Bool.or(String.eq(whole, "0"), Bool.not(String.starts_with(whole, "0"))), "Leading zero in HYPE amount")
    Input.check(Bool.and(Nat.is_le(places, 8n), Bool.or(Bool.not(has_frac), Nat.is_gt(places, 0n))), "Expected one to eight HYPE decimal places")
    Input.check(Bool.and(digits(whole), digits(frac)), "Expected a plain decimal HYPE amount")
    Input.require(Int.U64, Int.U64.read(whole ++ frac ++ String.repeat("0", Nat.sub(8n, places))), "HYPE amount out of range")

def parts(xs: List<&2, String>) -> IO(Int.U64):
  match xs:
    case [whole]:
      amount_parts(whole, "", False{})
    case [whole, frac]:
      amount_parts(whole, frac, True{})
    case _:
      IO.die(Int.U64, 1, "Expected a plain decimal HYPE amount")

def parse(text: String) -> IO(Int.U64):
  parts(String.split(text, '.'))
