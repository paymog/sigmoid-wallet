import Base
import ./swap-floor.bend as S
import ../amount-word.bend as W
import ../amount-word-proof.bend as P
import ../spend/quote-proof.bend as Q
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def least(+q: Nat, +bps: Nat, +m: Nat) -> Type:
  +p = Nat.mul(q, Nat.sub(10000n, bps))
  N.le(p, Nat.mul(m, 10000n)) & (N.le(m, q) & (@x:Nat -> N.lt(x, m) -> N.lt(Nat.mul(x, 10000n), p)))

def required(+n: Nat, q: Nat, bps: Nat, result: Maybe<&2, Word(n)>) -> Type:
  match result:
    case None{}: Empty
    case Some{m}: least(q, bps, Word.to_nat(n, m))

# One unit at 1 bps rounds down to zero; max uint256 at 0 bps overflows a narrow product.
law minimum_exact:
  for +n: Nat
  for +quote: Word(n)
  for +bps: Nat
  for valid: N.le(bps, 500n)
  required(Nat.add(n, 16n), Word.to_nat(n, quote), bps, S.minimum(n, quote, bps))

def smaller(+m: Nat, +p: Nat, +d: Nat, h: Q.lower(m, p, d), +x: Nat, lt: N.lt(x, m)) -> N.lt(Nat.mul(x, d), p):
  match m:
    case 0n: Empty.absurd(N.lt(Nat.mul(x, d), p), N.lt_zero(x)(lt))
    case 1n+ +k:
      N.lt_of_le_of_lt(Nat.mul(x, d), Nat.mul(k, d), p, N.mul_le_mul_right(x, k, d, N.le_of_lt_succ(x, k, lt)), h)

def upper(ok: Bool, +m: Nat, +q: Nat, +p: Nat, +d: Nat, e: {Nat.is_lt(q, m) == ok : Bool}, h: Q.lower(m, p, d), bound: N.le(p, Nat.mul(q, d))) -> N.le(m, q):
  match ok:
    case False{}: N.le_of_not_lt(q, m, e)
    case True{}: Empty.absurd(N.le(m, q), N.lt_irrefl(p)(N.lt_of_le_of_lt(p, Nat.mul(q, d), p, bound, smaller(m, p, d, h, q, e))))

def bounds(+m: Nat, +q: Nat, +p: Nat, +d: Nat, h: Q.lower(m, p, d), bound: N.le(p, Nat.mul(q, d))) ->
  N.le(m, q) & (@x:Nat -> N.lt(x, m) -> N.lt(Nat.mul(x, d), p)):
  match m:
    case 0n: (N.zero_le(q), x => lt => smaller(0n, p, d, h, x, lt))
    case 1n+ +k:
      +low : N.lt(Nat.mul(k, d), p) = h
      (upper(Nat.is_lt(q, 1n+k), 1n+k, q, p, d, {==}, low, bound), x => lt => smaller(1n+k, p, d, low, x, lt))

def finish(+n: Nat, +q: Nat, +bps: Nat, +v: Maybe<&2, Word(n)>,
    fit: N.lt(Nat.mul(q, Nat.sub(10000n, bps)), L.pow2(n)),
    result: Q.result(n, Nat.mul(q, Nat.sub(10000n, bps)), 10000n, v)) -> required(n, q, bps, v):
  match v:
    case None{}:
      B.false_ne_true()((%fit : {Bool.not(_) == True{} : Bool}; result))
    case Some{+w}:
      (_, pair) = result
      (enough, low) = pair
      +k = Nat.sub(10000n, bps)
      (enough, bounds(Word.to_nat(n, w), q, Nat.mul(q, k), 10000n, low, N.mul_le_mul_left(k, 10000n, q, N.sub_le(10000n, bps))))

def power(+n: Nat, +k: Nat) -> {L.pow2(Nat.add(n, k)) == Nat.mul(L.pow2(n), L.pow2(k)) : Nat}:
  match n:
    case 0n: Equal.sym(Nat, Nat.mul(1n, L.pow2(k)), L.pow2(k), N.one_mul(L.pow2(k)))
    case 1n+ +j:
      %Equal.sym(Nat, L.pow2(Nat.add(j, k)), Nat.mul(L.pow2(j), L.pow2(k)), power(j, k)) : {Nat.double(_) == Nat.mul(Nat.double(L.pow2(j)), L.pow2(k)) : Nat}
      N.double_mul(L.pow2(j), L.pow2(k))

def extend(+n: Nat, +k: Nat, +w: Word(n)) -> {Word.to_nat(Nat.add(n, k), W.join(n, k, w, Word.zero(k))) == Word.to_nat(n, w) : Nat}:
  +q = Word.to_nat(n, w)
  %Equal.sym(Nat, Word.to_nat(Nat.add(n, k), W.join(n, k, w, Word.zero(k))), Nat.add(q, Nat.mul(L.pow2(n), Word.to_nat(k, Word.zero(k)))), P.join(n, k, w, Word.zero(k))) : {_ == q : Nat}
  %Equal.sym(Nat, Word.to_nat(k, Word.zero(k)), 0n, L.word_zero_nat(k)) : {Nat.add(q, Nat.mul(L.pow2(n), _)) == q : Nat}
  %Equal.sym(Nat, Nat.mul(L.pow2(n), 0n), 0n, N.mul_zero(L.pow2(n))) : {Nat.add(q, _) == q : Nat}
  N.add_zero(q)

def room(+n: Nat, +k: Nat, +d: Nat, h: N.lt(d, L.pow2(k))) -> N.lt(d, L.pow2(Nat.add(n, k))):
  match n:
    case 0n: h
    case 1n+ +m:
      +p = L.pow2(Nat.add(m, k))
      N.lt_of_lt_of_le(d, p, Nat.double(p), room(m, k, d, h), N.le_double(p))

def minimum_exact(n, quote, bps, valid):
  +q = Word.to_nat(n, quote)
  +k = Nat.sub(10000n, bps)
  +width = Nat.add(n, 16n)
  +v = S.minimum(n, quote, bps)
  +wide = W.join(n, 16n, quote, Word.zero(16n))
  +factor = I.Int.bits(width, k)
  +den = I.Int.bits(width, 10000n)
  +small : N.lt(10000n, L.pow2(16n)) = {==}
  +hk = N.lt_of_le_of_lt(k, 10000n, L.pow2(16n), N.sub_le(10000n, bps), small)
  +fit : N.lt(Nat.mul(q, k), L.pow2(width)) = (
    %Equal.sym(Nat, L.pow2(width), Nat.mul(L.pow2(n), L.pow2(16n)), power(n, 16n)) : N.lt(Nat.mul(q, k), _)
    N.mul_lt_mul_of_lt_of_lt(q, k, L.pow2(n), L.pow2(16n), L.word_to_nat_lt(n, quote), hk))
  finish(width, q, bps, v, fit, (
    %extend(n, 16n, quote) : Q.result(width, Nat.mul(_, k), 10000n, v)
    %P.bits(width, k, room(n, 16n, k, hk)) : Q.result(width, Nat.mul(Word.to_nat(width, wide), _), 10000n, v)
    %P.bits(width, 10000n, room(n, 16n, 10000n, small)) : Q.result(width, Nat.mul(Word.to_nat(width, wide), Word.to_nat(width, factor)), _, v)
    Q.conversion(width, wide, factor, den)))
