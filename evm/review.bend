import Base
import ./intent.bend as Intent

def Octets() -> Data:
  Intent.Octets

# Convert exact amounts to decimal without storing a 256-bit value in Nat.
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

def decimal(xs: Octets) -> String:
  decimal_string(decimal_digits(xs, [0n]), "")

def scope(plan: Intent.Plan) -> String:
  Intent.Plan{_, _, network, _} = plan
  Intent.scope(network)

def lines(hex: Octets -> String, plan: Intent.Plan) -> List<&2, String>:
  Intent.Plan{_, _, network, t} = plan
  Intent.Transfer{_, nonce, tip, cap, gas, to, value} = t
  ["Destination: 0x" ++ hex(to),
   "Amount (" ++ Intent.symbol(network) ++ "): " ++ decimal(value) ++ " wei",
   "Nonce: " ++ decimal(nonce),
   "Gas limit: " ++ decimal(gas),
   "Max priority fee: " ++ decimal(tip) ++ " wei/gas",
   "Max fee: " ++ decimal(cap) ++ " wei/gas"]
