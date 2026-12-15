import Base
import ./sol-history.bend as H

law coverage:
  for +first: Nat
  for +limit: Nat
  for +signatures: List<&2, String>
  {H.complete(first, limit, signatures) == Bool.and(Nat.is_eq(first, 0n), Nat.is_lt(List.length(&2, String, signatures), limit)) : Bool}

def shorter(+limit: Nat, +xs: List<&2, String>) -> {H.exhausted(limit, xs) == Nat.is_lt(List.length(&2, String, xs), limit) : Bool}:
  match limit xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+k Con{_, tail}:
      shorter(k, tail)

def coverage(first, limit, signatures):
  match first:
    case 0n:
      shorter(limit, signatures)
    case 1n+_:
      {==}
