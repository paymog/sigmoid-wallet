import Base
import ./amount-word.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./amount-math.bend as M
import bend-kit-int@0.2.0.0/int.bend as Int

def scale(n: Nat, x: Nat) -> Nat:
  match n:
    case 0n: x
    case 1n+p: Nat.double(scale(p, x))

def bit.scale(b: Bool, +lo: Nat, +hi: Nat) ->
  {L.bit(b, Nat.add(lo, hi)) == Nat.add(L.bit(b, lo), Nat.double(hi)) : Nat}:
  match b:
    case False{}: N.double_add(lo, hi)
    case True{}:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(lo, hi)), Nat.add(Nat.double(lo), Nat.double(hi)), N.double_add(lo, hi))

def join.scale.step(+n: Nat, +m: Nat, +b: Bool, +lo: Word(n), +hi: Word(m),
    e: {Word.to_nat(Nat.add(n, m), W.join(n, m, lo, hi)) == Nat.add(Word.to_nat(n, lo), scale(n, Word.to_nat(m, hi))) : Nat}) ->
  {Word.to_nat(Nat.add(1n+n, m), W.join(1n+n, m, WCon{b, lo}, hi)) ==
    Nat.add(Word.to_nat(1n+n, WCon{b, lo}), scale(1n+n, Word.to_nat(m, hi))) : Nat}:
  +l = Word.to_nat(n, lo)
  +h = Word.to_nat(m, hi)
  %L.to_nat_con(Nat.add(n, m), b, W.join(n, m, lo, hi)) : {_ == Nat.add(Word.to_nat(1n+n, WCon{b, lo}), scale(1n+n, h)) : Nat}
  %L.to_nat_con(n, b, lo) : {L.bit(b, Word.to_nat(Nat.add(n, m), W.join(n, m, lo, hi))) == Nat.add(_, scale(1n+n, h)) : Nat}
  %Equal.sym(Nat, Word.to_nat(Nat.add(n, m), W.join(n, m, lo, hi)), Nat.add(l, scale(n, h)), e) :
    {L.bit(b, _) == Nat.add(L.bit(b, l), scale(1n+n, h)) : Nat}
  bit.scale(b, l, scale(n, h))

def join.scaled(+n: Nat, +m: Nat, +lo: Word(n), +hi: Word(m)) ->
  {Word.to_nat(Nat.add(n, m), W.join(n, m, lo, hi)) == Nat.add(Word.to_nat(n, lo), scale(n, Word.to_nat(m, hi))) : Nat}:
  match n lo:
    case 0n WNil{}: {==}
    case 1n+ +p WCon{+b, +t}:
      join.scale.step(p, m, b, t, hi, join.scaled(p, m, t, hi))

def scale.mathematical(+n: Nat, +x: Nat) -> {scale(n, x) == Nat.mul(L.pow2(n), x) : Nat}:
  match n:
    case 0n:
      N.one_mul_sym(x)
    case 1n+ +p:
      %N.double_mul(L.pow2(p), x) : {scale(1n+p, x) == _ : Nat}
      Equal.cong(Nat, Nat, Nat.double, scale(p, x), Nat.mul(L.pow2(p), x), scale.mathematical(p, x))

def join(+n: Nat, +m: Nat, +lo: Word(n), +hi: Word(m)) ->
  {Word.to_nat(Nat.add(n, m), W.join(n, m, lo, hi)) == Nat.add(Word.to_nat(n, lo), Nat.mul(L.pow2(n), Word.to_nat(m, hi))) : Nat}:
  %scale.mathematical(n, Word.to_nat(m, hi)) : {Word.to_nat(Nat.add(n, m), W.join(n, m, lo, hi)) == Nat.add(Word.to_nat(n, lo), _) : Nat}
  join.scaled(n, m, lo, hi)

def join.pair(+n: Nat, +m: Nat, pair: W.Split<n, m>) -> Word(Nat.add(n, m)):
  W.Pieces{lo, hi} = pair
  W.join(n, m, lo, hi)

def split.step(+n: Nat, +m: Nat, +b: Bool, +t: Word(Nat.add(n, m)), +pair: W.Split<n, m>,
    eq: {join.pair(n, m, pair) == t : Word(Nat.add(n, m))}) ->
  {join.pair(1n+n, m, W.split.step(n, m, b, pair)) == WCon{b, t} : Word(Nat.add(1n+n, m))}:
  W.Pieces{+lo, +hi} = pair
  Equal.cong(Word(Nat.add(n, m)), Word(Nat.add(1n+n, m)), x => WCon{b, x}, W.join(n, m, lo, hi), t, eq)

def split(+n: Nat, +m: Nat, +w: Word(Nat.add(n, m))) -> {join.pair(n, m, W.split(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n w:
    case 0n _:
      {==}
    case 1n+ +p WCon{+b, +t}:
      split.step(p, m, b, t, W.split(p, m, t), split(p, m, t))

def divmod.eta(p: Nat & Nat) -> {p == (Pair.fst(Nat, Nat, p), Pair.snd(Nat, Nat, p)) : Nat & Nat}:
  (q, r) = p
  {==}

def bit.digit(+d: Nat, h: N.lt(d, 2n)) -> {L.b2n(Nat.is_eq(d, 1n)) == d : Nat}:
  match d:
    case 0n: {==}
    case 1n: {==}
    case 2n+ +p:
      Empty.absurd({L.b2n(Nat.is_eq(2n+p, 1n)) == 2n+p : Nat}, N.lt_irrefl(p)(N.lt_of_lt_of_le(p, 0n, p, h, N.zero_le(p))))

def bit.value(+k: Nat) -> {L.bit(Nat.is_eq(Nat.mod(k, 2n), 1n), Nat.div(k, 2n)) == k : Nat}:
  +q = Nat.div(k, 2n)
  +r = Nat.mod(k, 2n)
  +c = Nat.is_eq(r, 1n)
  %Equal.sym(Nat, L.bit(c, q), Nat.add(L.b2n(c), Nat.double(q)), L.bit_nat(c, q)) : {_ == k : Nat}
  %Equal.sym(Nat, L.b2n(c), r, bit.digit(r, N.mod_lt(k, 1n))) : {Nat.add(_, Nat.double(q)) == k : Nat}
  %Equal.trans(Nat, Nat.mul(2n, q), Nat.add(q, q), Nat.double(q), N.two_mul(q), N.double_eq_add_sym(q)) :
    {Nat.add(r, _) == k : Nat}
  %N.add_comm(Nat.mul(2n, q), r) : {_ == k : Nat}
  N.div_add_mod(k, 2n)

def bits.step(+n: Nat, +k: Nat, +q: Nat, +r: Nat,
    e: {Nat.divmod(k, 2n) == (q, r) : Nat & Nat},
    eq: {Word.to_nat(n, Int.Int.bits(n, q)) == q : Nat},
    er: {L.bit(Nat.is_eq(r, 1n), q) == k : Nat}) ->
  {Word.to_nat(1n+n, Int.Int.bits(1n+n, k)) == k : Nat}:
  %Equal.sym(Nat & Nat, Nat.divmod(k, 2n), (q, r), e) :
    {Word.to_nat(1n+n, Int.Int.bits.go(1n+n, _)) == k : Nat}
  %L.to_nat_con(n, Nat.is_eq(r, 1n), Int.Int.bits(n, q)) : {_ == k : Nat}
  %Equal.sym(Nat, Word.to_nat(n, Int.Int.bits(n, q)), q, eq) : {L.bit(Nat.is_eq(r, 1n), _) == k : Nat}
  er

def bits(+n: Nat, +k: Nat, h: N.lt(k, L.pow2(n))) -> {Word.to_nat(n, Int.Int.bits(n, k)) == k : Nat}:
  match n:
    case 0n:
      Equal.sym(Nat, k, 0n, N.le_antisymm(k, 0n, N.le_of_lt_succ(k, 0n, h), N.zero_le(k)))
    case 1n+ +p:
      +q = Nat.div(k, 2n)
      +r = Nat.mod(k, 2n)
      +bound : N.lt(k, Nat.mul(2n, L.pow2(p))) = (
        %Equal.trans(Nat, Nat.double(L.pow2(p)), Nat.add(L.pow2(p), L.pow2(p)), Nat.mul(2n, L.pow2(p)),
          N.double_eq_add(L.pow2(p)), Equal.sym(Nat, Nat.mul(2n, L.pow2(p)), Nat.add(L.pow2(p), L.pow2(p)), N.two_mul(L.pow2(p)))) : N.lt(k, _)
        h
      )
      bits.step(p, k, q, r, divmod.eta(Nat.divmod(k, 2n)), bits(p, q, M.div_below(k, L.pow2(p), 2n, bound)), bit.value(k))

def from_le(+xs: M.Octets, valid: M.bounded(xs, 256n)) ->
  {Word.to_nat(W.width(List.length(&2, Nat, xs)), W.from_le(List.length(&2, Nat, xs), xs)) == M.little(xs, 256n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      (head, tail) = valid
      +n = List.length(&2, Nat, rest)
      +m = W.width(n)
      +lo = Int.Int.bits(8n, b)
      +hi = W.from_le(n, rest)
      %Equal.sym(Nat, Word.to_nat(8n+m, W.join(8n, m, lo, hi)), Nat.add(Word.to_nat(8n, lo), Nat.mul(256n, Word.to_nat(m, hi))), join(8n, m, lo, hi)) :
        {_ == M.little(b <> rest, 256n) : Nat}
      %bits(8n, b, head) : {Nat.add(Word.to_nat(8n, lo), Nat.mul(256n, Word.to_nat(m, hi))) == Nat.add(_, Nat.mul(256n, M.little(rest, 256n))) : Nat}
      Equal.cong(Nat, Nat, x => Nat.add(Word.to_nat(8n, lo), Nat.mul(256n, x)), Word.to_nat(m, hi), M.little(rest, 256n), from_le(rest, tail))

def from_le.bound(+xs: M.Octets, valid: M.bounded(xs, 256n)) ->
  N.lt(M.little(xs, 256n), L.pow2(W.width(List.length(&2, Nat, xs)))):
  +n = List.length(&2, Nat, xs)
  %from_le(xs, valid) : N.lt(_, L.pow2(W.width(n)))
  L.word_to_nat_lt(W.width(n), W.from_le(n, xs))
