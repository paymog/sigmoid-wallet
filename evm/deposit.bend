import Base
import ./intent.bend as I

def address() -> String:
  "0x2222222222222222222222222222222222222222"

def warning() -> String:
  "Deposit a positive multiple of 10000000000 wei. HyperCore would burn the remainder"

def scale() -> Nat:
  Nat.mul(10n, 1000000000n)

def check(xs: I.Octets, positive: Bool, rem: Nat, +scale: Nat) -> Bool:
  match xs:
    case Nil{}: positive && Nat.is_eq(rem, 0n)
    case Con{+b, rest}:
      # The largest intermediate is 256 * (10^10 - 1) + 255, below the native Nat limit.
      check(rest, positive || Nat.is_lt(0n, b), Nat.mod(Nat.add(Nat.mul(256n, rem), b), scale), scale)

def valid(value: I.Octets, divisor: Nat) -> Bool:
  check(value, False{}, 0n, divisor)
