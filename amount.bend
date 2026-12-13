import Base

def Octets() -> Data:
  List<&2, Nat>

# Convert exact amounts without storing the full value in a machine Nat.
def carry_digits(fuel: Nat, +carry: Nat) -> Octets:
  match fuel carry:
    case 1n+f 1n+_:
      Nat.mod(carry, 10n) <> carry_digits(f, Nat.div(carry, 10n))
    case _ _:
      []

def multiply_digits(digits: Octets, carry: Nat) -> Octets:
  match digits:
    case Con{d, rest}:
      +x = (d * 256n + carry : Nat)
      Nat.mod(x, 10n) <> multiply_digits(rest, Nat.div(x, 10n))
    case Nil{}:
      carry_digits(3n, carry)

def decimal_digits(xs: Octets, digits: Octets) -> Octets:
  match xs:
    case Con{b, rest}:
      decimal_digits(rest, multiply_digits(digits, b))
    case Nil{}:
      digits

def decimal_string(digits: Octets, acc: String) -> String:
  match digits:
    case Con{d, rest}:
      decimal_string(rest, SCon{Chr{U32.from_nat(48n+d)}, acc})
    case Nil{}:
      acc

def trim.step(zero: Bool, c: U32, tail: String, k: Unit -> String) -> String:
  match zero:
    case True{}:
      k(Unit{})
    case False{}:
      SCon{Chr{c}, tail}

def trim(s: String) -> String:
  match s:
    case SNil{}:
      "0"
    case SCon{Chr{+c}, +tail}:
      trim.step(U32.is_eq(c, 48), c, tail, _ => trim(tail))

def decimal(xs: Octets) -> String:
  trim(decimal_string(decimal_digits(xs, [0n]), ""))
