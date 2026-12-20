import Base
import ./decimal-proof.bend as Decimal
import ./facts.bend as F
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N


def value(w: Word(256n)) -> Nat:
  Word.to_nat(256n, w)


def plus(+n: Nat, w: Word(n), m: Maybe<&2, Word(n)>) -> Maybe<&2, Word(n)>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      I.Int.checked(n, I.Int.add_ov(n, False{}, w, b))

def accumulate(+n: Nat, +w: Word(n), +m: Maybe<&2, Word(n)>, +p: Nat, +h: Decimal.exact(n, m, p)) ->
  Decimal.exact(n, plus(n, w, m), Nat.add(Word.to_nat(n, w), p)):
  match m:
    case None{}:
      N.le_trans(L.pow2(n), p, Nat.add(Word.to_nat(n, w), p), h, N.le_add_left(p, Word.to_nat(n, w)))
    case Some{+b}:
      %h : Decimal.exact(n, plus(n, w, Some{b}), Nat.add(Word.to_nat(n, w), _))
      Decimal.addition(n, w, b)

def same_add(+w: Word(256n), +m: Maybe<&2, Word(256n)>) -> {plus(256n, w, m) == F.add(w, m) : Maybe<&2, Word(256n)>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def add(+w: Word(256n), +m: Maybe<&2, Word(256n)>, +p: Nat, +h: Decimal.exact(256n, m, p)) ->
  Decimal.exact(256n, F.add(w, m), Nat.add(value(w), p)):
  %same_add(w, m) : Decimal.exact(256n, _, Nat.add(value(w), p))
  accumulate(256n, w, m, p, h)
