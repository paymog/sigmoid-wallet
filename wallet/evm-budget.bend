import Base
import ../evm/intent.bend as I
import ../amount-word.bend as A
import ../amount.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int

# Even 128 gas limits of 2^24 times a 256-bit price fit in 288 bits.
def max_fee(gas: Nat, price: I.Octets) -> String:
  w = A.from_le(36n, List.reverse(&2, Nat, price))
  fee = Word.mul(288n, w, Int.Int.bits(288n, gas))
  Amount.decimal(A.octets(36n, fee, []))

def gas_cap() -> Nat:
  16777216n

def big(xs: I.Octets, acc: Nat) -> Nat:
  match xs:
    case Nil{}: acc
    case Con{x, tail}: big(tail, (acc * 256n + x : Nat))

def bounded(ok: Bool, gas: Nat) -> Maybe<&2, Nat>:
  match ok:
    case True{}: Some{gas}
    case False{}: None{}

def choose(short: Bool, floor: Nat, estimate: I.Octets) -> Maybe<&2, Nat>:
  match short:
    case False{}: None{}
    case True{}:
      +gas = Nat.max(floor, big(estimate, 0n))
      bounded(Nat.is_le(gas, gas_cap()), gas)

def gas_limit(floor: Nat, +estimate: I.Octets) -> Maybe<&2, Nat>:
  choose(Nat.is_le(List.length(&2, Nat, estimate), 4n), floor, estimate)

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
