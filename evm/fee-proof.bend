import Base
import ../spend/quote-proof.bend as Q
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exact(+n: Nat, p: Nat, result: Maybe<&2, Word(n)>) -> Type:
  match result:
    case None{}: N.le(L.pow2(n), p)
    case Some{w}: {Word.to_nat(n, w) == p : Nat}

def checked(fit: Bool, +n: Nat, +p: Nat, +w: Word(n),
  small: {Nat.is_lt(p, L.pow2(n)) == fit : Bool},
  eq: {Word.to_nat(n, w) == Nat.mod(p, L.pow2(n)) : Nat}) ->
  exact(n, p, I.Int.checked(n, (Bool.not(fit), w))):
  match fit:
    case False{}: N.le_of_not_lt(p, L.pow2(n), small)
    case True{}: Equal.trans(Nat, Word.to_nat(n, w), Nat.mod(p, L.pow2(n)), p, eq, N.mod_eq_of_lt(p, L.pow2(n), small))

def product(+n: Nat, +a: Word(n), +b: Word(n)) ->
  exact(n, Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)), I.Int.checked(n, I.Int.mul_ov(n, False{}, a, b))):
  +m = Word.mul(n, a, b)
  +p = Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b))
  +ov = Bool.or(Bool.and(Bool.not(I.Int.is_zero(n, b)), Bool.not(I.Int.is_eq(n, I.Int.div(n, False{}, m, b), a))), False{})
  %Equal.sym(Bool, ov, Bool.not(Nat.is_lt(p, L.pow2(n))), Q.mul_overflow(n, a, b)) :
    exact(n, p, I.Int.checked(n, (_, m)))
  checked(Nat.is_lt(p, L.pow2(n)), n, p, m, {==}, L.word_mul_mod(n, a, b))

def overflow(+n: Nat, +p: Nat, +result: Maybe<&2, Word(n)>, h: exact(n, p, result), high: N.le(L.pow2(n), p)) ->
  {result == None{} : Maybe<&2, Word(n)>}:
  match result:
    case None{}: {==}
    case Some{+w}:
      +lt : N.lt(p, L.pow2(n)) = (%h : N.lt(_, L.pow2(n)); L.word_to_nat_lt(n, w))
      Empty.absurd({result == None{} : Maybe<&2, Word(n)>}, N.lt_irrefl(p)(N.lt_of_lt_of_le(p, L.pow2(n), p, lt, high)))
