import Base
import ./psbt.bend as F
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

law agreement:
  for +saved: Tx.Tx
  for +returned: Tx.Tx
  for accepted: {F.matches(saved, returned) == True{} : Bool}
  {Tx.serialize.legacy(saved) == Tx.serialize.legacy(returned) : List<&2, Nat>}

law complete:
  for +saved: Tx.Tx
  for +returned: Tx.Tx
  for same: {Tx.serialize.legacy(saved) == Tx.serialize.legacy(returned) : List<&2, Nat>}
  {F.matches(saved, returned) == True{} : Bool}

def equal(+a: List<&2, Nat>, +b: List<&2, Nat>, +h: {P.same(a, b) == True{} : Bool}) -> {a == b : List<&2, Nat>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      Empty.absurd({[] == y <> ys : List<&2, Nat>}, B.false_ne_true()(h))
    case Con{x, xs} Nil{}:
      Empty.absurd({x <> xs == [] : List<&2, Nat>}, B.false_ne_true()(h))
    case Con{+x, +xs} Con{+y, +ys}:
      head = N.eq_of_is_eq(x, y, B.eq_true_of_and_left(Nat.is_eq(x, y), P.same(xs, ys), h))
      tail = equal(xs, ys, B.eq_true_of_and_right(Nat.is_eq(x, y), P.same(xs, ys), h))
      %head : {x <> xs == _ <> ys : List<&2, Nat>}
      %tail : {x <> xs == x <> _ : List<&2, Nat>}
      {==}

def refl(+xs: List<&2, Nat>) -> {P.same(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %N.is_eq_refl_sym(x) : {Bool.and(_, P.same(rest, rest)) == True{} : Bool}
      refl(rest)

def agreement(saved, returned, accepted):
  equal(Tx.serialize.legacy(saved), Tx.serialize.legacy(returned), accepted)

def complete(saved, returned, same):
  %same : {P.same(Tx.serialize.legacy(saved), _) == True{} : Bool}
  refl(Tx.serialize.legacy(saved))
