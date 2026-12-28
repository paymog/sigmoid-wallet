import Base
import ./intent.bend as I

def pad(+xs: I.Octets) -> I.Octets:
  List.append(&2, Nat, List.replicate(Nat, Nat.sub(32n, List.length(&2, Nat, xs)), 0n), xs)

def digits(xs: I.Octets) -> Bool:
  match xs:
    case Nil{}: True{}
    case n <> rest: Nat.is_lt(n, 256n) && digits(rest)

def sized(+xs: I.Octets, width: Nat) -> Bool:
  digits(xs) && Nat.is_eq(List.length(&2, Nat, xs), width)

def decoded(xs: I.Octets, result: Maybe<&2, I.Octets>) -> Bool:
  match result:
    case None{}: False{}
    case Some{ys}: I.equal_bytes(xs, ys)
