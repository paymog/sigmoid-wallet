import Base
import ../evm/intent.bend as I

def digit(xs: I.Octets) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, _}:
      x

def rest(xs: I.Octets) -> I.Octets:
  List.drop(&2, Nat, xs, 1n)

# The carry counts whole bytes of debt, rounded up after subtracting the funded byte.
def fits(n: Nat, +gas: Nat, +price: I.Octets, +value: I.Octets, +funds: I.Octets, carry: Nat) -> Bool:
  match n:
    case 0n:
      Nat.is_le(carry, 0n)
    case 1n+k:
      due = Nat.add(carry, Nat.add(Nat.mul(gas, digit(price)), digit(value)))
      next = Nat.div(Nat.add(Nat.sub(255n, digit(funds)), due), 256n)
      fits(k, gas, rest(price), rest(value), rest(funds), next)

def covers(gas: Nat, price: I.Octets, value: I.Octets, funds: I.Octets) -> Bool:
  fits(32n, gas, List.reverse(&2, Nat, price), List.reverse(&2, Nat, value), List.reverse(&2, Nat, funds), 0n)

def permitted(gas: Nat, price: I.Octets, amount: I.Octets, limit: I.Octets) -> Bool:
  Nat.is_lt(0n, List.length(&2, Nat, amount)) && covers(gas, price, [], limit)
