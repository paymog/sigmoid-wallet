import Base
import ../amount-ratio.bend as Ratio
import ./rules.bend as R
import ./rules-proof.bend as RP
import ./quote.bend as Q
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as S

def full(+r: Q.Quote) -> {List.is_empty(&2, String, Q.lines(r)) == False{} : Bool}:
  match r:
    case Q.Quote{_, _, _, _, _, _}:
      {==}

def decode(+r: Q.Quote) -> {Q.decode(Q.lines(r)) == Some{r} : Maybe<&2, Q.Quote>}:
  match r:
    case Q.Quote{_, _, _, _, _, _}:
      {==}

law roundtrip:
  for +r: Q.Quote
  for +ok: {Q.valid(r) == True{} : Bool}
  {Q.parse(Q.show(r)) == Some{r} : Maybe<&2, Q.Quote>}

def roundtrip(r, ok):
  +s = Q.show(r)
  +ls = Q.lines(r)
  +joined = RP.nonempty(ls, B.eq_true_of_and_left(R.safe(ls), Q.checks(r), ok), full(r))
  %Equal.sym(RP.Lines, String.lines(s), ls, joined) : {Q.verify(Q.decode(_), s) == Some{r} : Maybe<&2, Q.Quote>}
  %Equal.sym(Maybe<&2, Q.Quote>, Q.decode(ls), Some{r}, decode(r)) : {Q.verify(_, s) == Some{r} : Maybe<&2, Q.Quote>}
  %Equal.sym(Bool, Q.valid(r), True{}, ok) : {Q.accept(Bool.and(_, String.eq(s, s)), r) == Some{r} : Maybe<&2, Q.Quote>}
  %S.eq_refl_sym(s) : {Q.accept(_, r) == Some{r} : Maybe<&2, Q.Quote>}
  {==}

def evidence(m: Maybe<&2, Q.Quote>, s: String) -> Type:
  match m:
    case None{}:
      Unit
    case Some{r}:
      {Q.show(r) == s : String}

def accepted(ok: Bool, +r: Q.Quote, +s: String, +e: {Bool.and(Q.valid(r), String.eq(Q.show(r), s)) == ok : Bool}) -> evidence(Q.accept(ok, r), s):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      S.eq_of_eq_true(Q.show(r), s, B.eq_true_of_and_right(Q.valid(r), String.eq(Q.show(r), s), e))

def verified(+m: Maybe<&2, Q.Quote>, +s: String) -> evidence(Q.verify(m, s), s):
  match m:
    case None{}:
      Unit{}
    case Some{+r}:
      accepted(Bool.and(Q.valid(r), String.eq(Q.show(r), s)), r, s, {==})

law canonical:
  for +s: String
  for +r: Q.Quote
  for +parsed: {Q.parse(s) == Some{r} : Maybe<&2, Q.Quote>}
  {Q.show(r) == s : String}

def canonical(s, r, parsed):
  %parsed : evidence(_, s)
  verified(Q.decode(String.lines(s)), s)

def current(w: Q.Validity) -> Bool:
  match w:
    case Q.Current{}:
      True{}
    case Q.Early{}:
      False{}
    case Q.Expired{}:
      False{}

def endpoints(a: Bool, b: Bool) ->
  {current(Bool.pick(Q.Validity, a, Bool.pick(Q.Validity, b, Q.Current{}, Q.Expired{}), Q.Early{})) == Bool.and(a, b) : Bool}:
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

law window_exact:
  for +start: Nat
  for +end: Nat
  for +now: Nat
  {current(Q.window(start, end, now)) == Bool.and(Nat.is_le(start, now), Nat.is_le(now, end)) : Bool}

def window_exact(start, end, now):
  endpoints(Nat.is_le(start, now), Nat.is_le(now, end))

# Adapt the generic word proofs from bend-kit int/div-core-proof.bend and int/mul-proof.bend to the pinned hub types.
def div_spec(+p: Nat, +n: Nat, a: Word(p), +b: Word(n), qr: Word(p) & Word(n)) -> Type:
  (q, +r) = qr
  {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat} &
  N.lt(Word.to_nat(n, r), Word.to_nat(n, b))

def finish(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +q: Word(p), +r: Word(n),
  +digit: Bool, +taken: Bool, +s: Word(n),
  ih: {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat},
  hr: N.lt(Word.to_nat(n, s), Word.to_nat(n, b)),
  e: {Nat.add(L.scale(taken, Word.to_nat(n, b)), Word.to_nat(n, s)) == L.bit(digit, Word.to_nat(n, r)) : Nat}) ->
  div_spec(1n+p, n, WCon{digit, a}, b, (WCon{taken, q}, s)):
  +bn = Word.to_nat(n, b)
  +qn = Word.to_nat(p, q)
  +rn = Word.to_nat(n, r)
  +sn = Word.to_nat(n, s)
  +an = Word.to_nat(p, a)
  (
    (%L.to_nat_con(p, taken, q) : {Nat.add(Nat.mul(_, bn), sn) == Word.to_nat(1n+p, WCon{digit, a}) : Nat}
    %L.to_nat_con(p, digit, a) : {Nat.add(Nat.mul(L.bit(taken, qn), bn), sn) == _ : Nat}
    %ih : {Nat.add(Nat.mul(L.bit(taken, qn), bn), sn) == L.bit(digit, _) : Nat}
    L.divmod_step_eq(taken, digit, qn, bn, rn, sn, e)),
    hr
  )

def exact_sub(+n: Nat, +s: Word(n), +b: Word(n), +x: Nat,
  +h: N.le(Word.to_nat(n, b), Word.to_nat(n, s)), e: {Word.to_nat(n, s) == x : Nat}) ->
  {Nat.add(Word.to_nat(n, b), Word.to_nat(n, Word.sub(n, s, b))) == x : Nat}:
  +sn = Word.to_nat(n, s)
  +bn = Word.to_nat(n, b)
  %e : {Nat.add(bn, Word.to_nat(n, Word.sub(n, s, b))) == _ : Nat}
  %Equal.sym(Nat, Word.to_nat(n, Word.sub(n, s, b)), Nat.sub(sn, bn), L.word_sub_nat(n, s, b, h)) :
    {Nat.add(bn, _) == sn : Nat}
  N.add_sub_of_le(bn, sn, h)

def carry_sub(+n: Nat, +s: Word(n), +b: Word(n), +x: Nat,
  h: N.lt(Word.to_nat(n, s), Word.to_nat(n, b)), e: {Nat.add(Word.to_nat(n, s), L.pow2(n)) == x : Nat}) ->
  {Nat.add(Word.to_nat(n, b), Word.to_nat(n, Word.sub(n, s, b))) == x : Nat}:
  +m = L.pow2(n)
  +sn = Word.to_nat(n, s)
  +bn = Word.to_nat(n, b)
  %e : {Nat.add(bn, Word.to_nat(n, Word.sub(n, s, b))) == _ : Nat}
  %Equal.sym(Nat, Word.to_nat(n, Word.sub(n, s, b)), Nat.sub(Nat.add(sn, m), bn), L.word_sub_wrap(n, s, b, h)) :
    {Nat.add(bn, _) == Nat.add(sn, m) : Nat}
  N.add_sub_of_le(bn, Nat.add(sn, m),
    N.le_trans(bn, m, Nat.add(sn, m), N.le_of_lt(bn, m, L.word_to_nat_lt(n, b)), N.le_add_left(m, sn)))

def word_ge(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Cmp.is_ge(Word.cmp(n, a, b)) == Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) : Bool}:
  %Equal.sym(Cmp, Word.cmp(n, a, b), Nat.cmp(Word.to_nat(n, a), Word.to_nat(n, b)), L.word_cmp_nat(n, a, b)) :
    {Cmp.is_ge(_) == Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) : Bool}
  N.is_ge_eq_is_le(Word.to_nat(n, a), Word.to_nat(n, b))

def step(carry: Bool, ge: Bool, +p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +q: Word(p), +r: Word(n),
  +digit: Bool, +s: Word(n),
  ih: {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat},
  +hr: N.lt(Word.to_nat(n, r), Word.to_nat(n, b)),
  +e: {Nat.add(Word.to_nat(n, s), L.scale(carry, L.pow2(n))) == L.bit(digit, Word.to_nat(n, r)) : Nat},
  hge: {ge == Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, s)) : Bool}) ->
  div_spec(1n+p, n, WCon{digit, a}, b, Int.Int.udivmod.fin(p, q, n, s, b, Bool.or(carry, ge))):
  match carry ge:
    case False{} False{}:
      +sn = Word.to_nat(n, s)
      +bn = Word.to_nat(n, b)
      finish(p, n, a, b, q, r, digit, False{}, s, ih,
        N.lt_of_not_le(bn, sn, Equal.sym(Bool, False{}, Nat.is_le(bn, sn), hge)),
        (%N.add_zero(sn) : {_ == L.bit(digit, Word.to_nat(n, r)) : Nat}
          e))
    case False{} True{}:
      +sn = Word.to_nat(n, s)
      +bn = Word.to_nat(n, b)
      +out = Word.sub(n, s, b)
      +er = exact_sub(n, s, b, L.bit(digit, Word.to_nat(n, r)),
        Equal.sym(Bool, True{}, Nat.is_le(bn, sn), hge),
        (%N.add_zero(sn) : {_ == L.bit(digit, Word.to_nat(n, r)) : Nat}
          e))
      finish(p, n, a, b, q, r, digit, True{}, out, ih,
        L.remainder_lt(bn, Word.to_nat(n, out), digit, Word.to_nat(n, r), er, hr), er)
    case True{} _:
      +sn = Word.to_nat(n, s)
      +bn = Word.to_nat(n, b)
      +rn = Word.to_nat(n, r)
      +m = L.pow2(n)
      +out = Word.sub(n, s, b)
      +er = carry_sub(n, s, b, L.bit(digit, rn),
        L.carry_remainder_lt(sn, m, bn, digit, rn, e, hr, L.word_to_nat_lt(n, b)), e)
      finish(p, n, a, b, q, r, digit, True{}, out, ih,
        L.remainder_lt(bn, Word.to_nat(n, out), digit, rn, er, hr), er)

def shifted(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +q: Word(p), +r: Word(n),
  +digit: Bool, ts: Bool & Word(n),
  ih: {Nat.add(Nat.mul(Word.to_nat(p, q), Word.to_nat(n, b)), Word.to_nat(n, r)) == Word.to_nat(p, a) : Nat},
  hr: N.lt(Word.to_nat(n, r), Word.to_nat(n, b)),
  e: {L.shl_value(n, ts) == L.bit(digit, Word.to_nat(n, r)) : Nat}) ->
  div_spec(1n+p, n, WCon{digit, a}, b, Int.Int.udivmod.shl(p, q, n, b, ts)):
  (+carry, +s) = ts
  step(carry, Cmp.is_ge(Word.cmp(n, s, b)), p, n, a, b, q, r, digit, s, ih, hr, e, word_ge(n, s, b))

def extend(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +digit: Bool, qr: Word(p) & Word(n),
  spec: div_spec(p, n, a, b, qr)) ->
  div_spec(1n+p, n, WCon{digit, a}, b, Int.Int.udivmod.rec(p, digit, n, b, qr)):
  (q, +r) = qr
  (ih, hr) = spec
  shifted(p, n, a, b, q, r, digit, Word.shl.out(n, digit, r), ih, hr,
    Equal.trans(Nat, L.shl_value(n, Word.shl.out(n, digit, r)),
      Nat.add(L.b2n(digit), Nat.double(Word.to_nat(n, r))), L.bit(digit, Word.to_nat(n, r)),
      L.word_shl_out_nat(n, digit, r),
      Equal.sym(Nat, L.bit(digit, Word.to_nat(n, r)), Nat.add(L.b2n(digit), Nat.double(Word.to_nat(n, r))),
        L.bit_nat(digit, Word.to_nat(n, r)))))

def div_word(+p: Nat, +n: Nat, +a: Word(p), +b: Word(n), +positive: N.lt(0n, Word.to_nat(n, b))) ->
  div_spec(p, n, a, b, Int.Int.udivmod.go(p, a, n, b)):
  match p a:
    case 0n WNil{}:
      (L.word_zero_nat(n),
        (%Equal.sym(Nat, Word.to_nat(n, Word.zero(n)), 0n, L.word_zero_nat(n)) : N.lt(_, Word.to_nat(n, b))
          positive))
    case 1n+ +k WCon{digit, +tail}:
      extend(k, n, tail, b, digit, Int.Int.udivmod.go(k, tail, n, b), div_word(k, n, tail, b, positive))

def nonzero(n: Nat, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> N.lt(0n, n):
  match n:
    case 0n:
      Empty.absurd(N.lt(0n, 0n), N.zero_ne_succ(0n)(Equal.cong(Bool, Nat, v => Bool.pick(Nat, v, 0n, 1n), True{}, False{}, h)))
    case 1n+k:
      {==}

def project(+n: Nat, +a: Word(n), +b: Word(n), qr: Word(n) & Word(n),
  positive: N.lt(0n, Word.to_nat(n, b)), spec: div_spec(n, n, a, b, qr)) ->
  {Word.to_nat(n, Int.Int.fst(n, qr)) == Nat.div(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat} &
  {Word.to_nat(n, Int.Int.snd(n, qr)) == Nat.mod(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  (+q, +r) = qr
  (+e, +hr) = spec
  +an = Word.to_nat(n, a)
  +bn = Word.to_nat(n, b)
  +qn = Word.to_nat(n, q)
  +rn = Word.to_nat(n, r)
  (L.div_unique(bn, qn, rn, an, positive, hr, e), L.mod_unique(qn, rn, an, bn, hr, e))

def word_zero_test(+n: Nat, +w: Word(n)) ->
  {Int.Int.is_zero(n, w) == Nat.is_eq(Word.to_nat(n, w), 0n) : Bool}:
  %L.word_zero_nat(n) : {Int.Int.is_zero(n, w) == Nat.is_eq(Word.to_nat(n, w), _) : Bool}
  Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(n, w, Word.zero(n)),
    Nat.cmp(Word.to_nat(n, w), Word.to_nat(n, Word.zero(n))), L.word_cmp_nat(n, w, Word.zero(n)))

def word_divmod_case(zero: Bool, +n: Nat, +a: Word(n), +b: Word(n),
  test: {zero == Nat.is_eq(Word.to_nat(n, b), 0n) : Bool}) ->
  {Word.to_nat(n, Int.Int.fst(n, Int.Int.divmod.if(zero, False{}, n, a, b))) ==
    Nat.div(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat} &
  {Word.to_nat(n, Int.Int.snd(n, Int.Int.divmod.if(zero, False{}, n, a, b))) ==
    Nat.mod(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  match zero:
    case False{}:
      +h = nonzero(Word.to_nat(n, b), Equal.sym(Bool, False{}, Nat.is_eq(Word.to_nat(n, b), 0n), test))
      project(n, a, b, Int.Int.udivmod.go(n, a, n, b), h, div_word(n, n, a, b, h))
    case True{}:
      +v = Word.to_nat(n, b)
      +a0 = Word.to_nat(n, a)
      %Equal.sym(Nat, v, 0n, N.eq_of_is_eq(v, 0n, Equal.sym(Bool, True{}, Nat.is_eq(v, 0n), test))) :
        {Word.to_nat(n, Word.zero(n)) == Nat.div(a0, _) : Nat} & {a0 == Nat.mod(a0, _) : Nat}
      (L.word_zero_nat(n), {==})


def or_false(v: Bool) -> {Bool.or(v, False{}) == v : Bool}:
  match v:
    case False{}:
      {==}
    case True{}:
      {==}

def lt_not_eq(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case GT{}:
      {==}
    case EQ{}:
      Equal.sym(Bool, False{}, True{}, h)

# For a positive divisor b, dividing the wrapped product back by b recovers
# a exactly when reduction has not removed any multiple of the modulus.
def mul_test(+b: Nat, fits: Bool, +a: Nat, +r: Nat, +m: Nat,
  flag: {fits == Nat.is_lt(Nat.mul(a, b), m) : Bool},
  eq: {r == Nat.mod(Nat.mul(a, b), m) : Nat}, hr: N.lt(r, m)) ->
  {Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(Nat.is_eq(Nat.div(r, b), a))) == Bool.not(fits) : Bool}:
  match b fits:
    case 0n _:
      +pos = N.lt_of_le_of_lt(0n, r, m, N.zero_le(r), hr)
      %Equal.sym(Bool, fits, Nat.is_lt(Nat.mul(a, 0n), m), flag) : {False{} == Bool.not(_) : Bool}
      %Equal.sym(Nat, Nat.mul(a, 0n), 0n, N.mul_zero(a)) : {False{} == Bool.not(Nat.is_lt(_, m)) : Bool}
      %Equal.sym(Bool, Nat.is_lt(0n, m), True{}, pos) : {False{} == Bool.not(_) : Bool}
      {==}
    case 1n+ +p True{}:
      +product = Nat.mul(a, 1n+p)
      +hp = Equal.sym(Bool, True{}, Nat.is_lt(product, m), flag)
      +same = Equal.trans(Nat, r, Nat.mod(product, m), product, eq, N.mod_eq_of_lt(product, m, hp))
      %Equal.sym(Nat, r, product, same) : {Bool.not(Nat.is_eq(Nat.div(_, 1n+p), a)) == False{} : Bool}
      %Equal.sym(Nat, Nat.div(product, 1n+p), a, N.mul_div_cancel(a, p)) : {Bool.not(Nat.is_eq(_, a)) == False{} : Bool}
      %Equal.sym(Bool, Nat.is_eq(a, a), True{}, N.is_eq_refl(a)) : {Bool.not(_) == False{} : Bool}
      {==}
    case 1n+ +p False{}:
      +b = {1n+p : Nat}
      +product = Nat.mul(a, b)
      +q = Nat.div(r, b)
      +too_big = N.le_of_not_lt(product, m, Equal.sym(Bool, False{}, Nat.is_lt(product, m), flag))
      +short = N.lt_of_mul_lt_mul_right(q, a, b,
        N.lt_of_le_of_lt(Nat.mul(q, b), r, product, N.div_mul_le_self(r, b), N.lt_of_lt_of_le(r, m, product, hr, too_big)))
      %Equal.sym(Bool, Nat.is_eq(q, a), False{}, lt_not_eq(Nat.cmp(q, a), short)) : {Bool.not(_) == True{} : Bool}
      {==}

def word_eq_nat(+n: Nat, +x: Word(n), +y: Word(n)) ->
  {Int.Int.is_eq(n, x, y) == Nat.is_eq(Word.to_nat(n, x), Word.to_nat(n, y)) : Bool}:
  Equal.cong(Cmp, Bool, Cmp.is_eq, Word.cmp(n, x, y), Nat.cmp(Word.to_nat(n, x), Word.to_nat(n, y)), L.word_cmp_nat(n, x, y))

def div_nat(+n: Nat, +x: Word(n), +y: Word(n),
  proof: {Word.to_nat(n, Int.Int.div(n, False{}, x, y)) == Nat.div(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat} &
    {Word.to_nat(n, Int.Int.mod(n, False{}, x, y)) == Nat.mod(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat}) ->
  {Word.to_nat(n, Int.Int.div(n, False{}, x, y)) == Nat.div(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat}:
  (quotient, remainder) = proof
  quotient

def mul_overflow(+n: Nat, +x: Word(n), +y: Word(n)) ->
  {Bool.or(Bool.and(Bool.not(Int.Int.is_zero(n, y)),
    Bool.not(Int.Int.is_eq(n, Int.Int.div(n, False{}, Word.mul(n, x, y), y), x))), False{}) ==
    Bool.not(Nat.is_lt(Nat.mul(Word.to_nat(n, x), Word.to_nat(n, y)), L.pow2(n))) : Bool}:
  +r = Word.mul(n, x, y)
  +a = Word.to_nat(n, x)
  +b = Word.to_nat(n, y)
  +rv = Word.to_nat(n, r)
  +m = L.pow2(n)
  +q = Int.Int.div(n, False{}, r, y)
  +f = Bool.not(Nat.is_lt(Nat.mul(a, b), m))
  %Equal.sym(Bool, Int.Int.is_zero(n, y), Nat.is_eq(b, 0n), word_zero_test(n, y)) :
    {Bool.or(Bool.and(Bool.not(_), Bool.not(Int.Int.is_eq(n, q, x))), False{}) == f : Bool}
  %Equal.sym(Bool, Int.Int.is_eq(n, q, x), Nat.is_eq(Word.to_nat(n, q), a), word_eq_nat(n, q, x)) :
    {Bool.or(Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(_)), False{}) == f : Bool}
  %Equal.sym(Nat, Word.to_nat(n, q), Nat.div(rv, b),
    div_nat(n, r, y, word_divmod_case(Int.Int.is_zero(n, y), n, r, y, word_zero_test(n, y)))) :
    {Bool.or(Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(Nat.is_eq(_, a))), False{}) == f : Bool}
  +test = Bool.and(Bool.not(Nat.is_eq(b, 0n)), Bool.not(Nat.is_eq(Nat.div(rv, b), a)))
  Equal.trans(Bool, Bool.or(test, False{}), test, f, or_false(test),
    mul_test(b, Nat.is_lt(Nat.mul(a, b), m), a, rv, m, {==}, L.word_mul_mod(n, x, y), L.word_to_nat_lt(n, r)))

def lower(v: Nat, p: Nat, d: Nat) -> Type:
  match v:
    case 0n:
      Unit
    case 1n+q:
      N.lt(Nat.mul(q, d), p)

def exact(+v: Nat, +p: Nat, +d: Nat) -> Type:
  N.le(p, Nat.mul(v, d)) & lower(v, p, d)

def even(+q: Nat, +d: Nat, pos: N.lt(0n, d)) -> exact(q, Nat.mul(q, d), d):
  match q:
    case 0n:
      (N.le_refl(0n), Unit{})
    case 1n+ +k:
      (N.le_refl(Nat.mul(1n+k, d)), N.add_lt_add_right(0n, d, Nat.mul(k, d), pos))

def up(+q: Nat, +r: Nat, +d: Nat, pos: N.lt(0n, r), small: N.lt(r, d)) ->
  exact(1n+q, Nat.add(Nat.mul(q, d), r), d):
  +x = Nat.mul(q, d)
  (%N.add_comm(x, d) : N.le(Nat.add(x, r), _)
   N.le_of_lt(Nat.add(x, r), Nat.add(x, d), N.add_lt_add_left(r, d, x, small)),
   (%N.add_zero(x) : N.lt(_, Nat.add(x, r))
    N.add_lt_add_left(0n, r, x, pos)))

def room(+d: Nat, +q: Nat, +r: Nat, +m: Nat, pos: N.lt(0n, d), hr: N.lt(0n, r), fits: N.lt(Nat.add(Nat.mul(q, d), r), m)) ->
  N.lt(1n+q, m):
  match d:
    case 0n:
      Empty.absurd(N.lt(1n+q, m), N.lt_irrefl(0n)(pos))
    case 1n+ +k:
      +x = Nat.mul(q, 1n+k)
      +less = N.lt_of_le_of_lt(q, x, Nat.add(x, r), N.le_mul_of_pos_right(q, k),
        (%N.add_zero(x) : N.lt(_, Nat.add(x, r))
         N.add_lt_add_left(0n, r, x, hr)))
      N.lt_of_le_of_lt(1n+q, Nat.add(x, r), m, N.succ_le_of_lt(q, Nat.add(x, r), less), fits)

def rounding(z: Bool, +n: Nat, +q: Word(n), +r: Nat, +d: Nat, +p: Nat,
  test: {z == Nat.is_eq(r, 0n) : Bool}, +pos: N.lt(0n, d), small: N.lt(r, d),
  +e: {Nat.add(Nat.mul(Word.to_nat(n, q), d), r) == p : Nat}, fits: N.lt(p, L.pow2(n))) ->
  exact(Word.to_nat(n, Bool.pick(Unit -> Word(n), z, _ => q, _ => Word.inc(n, q))(Unit{})), p, d):
  match z:
    case True{}:
      +a = Word.to_nat(n, q)
      +x = Nat.mul(a, d)
      %e : exact(a, _, d)
      %Equal.sym(Nat, r, 0n, N.eq_of_is_eq(r, 0n, Equal.sym(Bool, True{}, Nat.is_eq(r, 0n), test))) : exact(a, Nat.add(x, _), d)
      %N.add_zero_sym(x) : exact(a, _, d)
      even(a, d, pos)
    case False{}:
      +a = Word.to_nat(n, q)
      +hr = nonzero(r, Equal.sym(Bool, False{}, Nat.is_eq(r, 0n), test))
      +h = room(d, a, r, L.pow2(n), pos, hr, L.lt_rw(Nat.add(Nat.mul(a, d), r), p, L.pow2(n), e, fits))
      %Equal.sym(Nat, Word.to_nat(n, Word.inc(n, q)), 1n+a, L.word_inc_nat(n, q, h)) : exact(_, p, d)
      %e : exact(1n+a, _, d)
      up(a, r, d, hr, small)

def rounded(+n: Nat, +p: Word(n), +d: Word(n), qr: Word(n) & Word(n), pos: N.lt(0n, Word.to_nat(n, d)),
  spec: div_spec(n, n, p, d, qr)) -> exact(Word.to_nat(n, Ratio.round(n, qr)), Word.to_nat(n, p), Word.to_nat(n, d)):
  (+q, +r) = qr
  (e, small) = spec
  rounding(Int.Int.is_zero(n, r), n, q, Word.to_nat(n, r), Word.to_nat(n, d), Word.to_nat(n, p), word_zero_test(n, r), pos, small, e, L.word_to_nat_lt(n, p))

def result(+n: Nat, +p: Nat, +d: Nat, m: Maybe<&2, Word(n)>) -> Type:
  match m:
    case None{}:
      {Bool.or(Nat.is_eq(d, 0n), Bool.not(Nat.is_lt(p, L.pow2(n)))) == True{} : Bool}
    case Some{v}:
      {Bool.or(Nat.is_eq(d, 0n), Bool.not(Nat.is_lt(p, L.pow2(n)))) == False{} : Bool} & exact(Word.to_nat(n, v), p, d)

def fits(b: Bool, h: {False{} == Bool.not(b) : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def product(z: Bool, ov: Bool, +n: Nat, +p: Nat, +d: Word(n), +x: Word(n),
  +zero: {z == Nat.is_eq(Word.to_nat(n, d), 0n) : Bool},
  +overflow: {ov == Bool.not(Nat.is_lt(p, L.pow2(n))) : Bool},
  reduced: {Word.to_nat(n, x) == Nat.mod(p, L.pow2(n)) : Nat}) ->
  result(n, p, Word.to_nat(n, d), Ratio.divide(n, z, Int.Int.checked(n, (ov, x)), d)):
  match z ov:
    case True{} _:
      %zero : {Bool.or(_, Bool.not(Nat.is_lt(p, L.pow2(n)))) == True{} : Bool}
      {==}
    case False{} True{}:
      %zero : {Bool.or(_, Bool.not(Nat.is_lt(p, L.pow2(n)))) == True{} : Bool}
      Equal.sym(Bool, True{}, Bool.not(Nat.is_lt(p, L.pow2(n))), overflow)
    case False{} False{}:
      +dn = Word.to_nat(n, d)
      +pos = nonzero(dn, Equal.sym(Bool, False{}, Nat.is_eq(dn, 0n), zero))
      +fit = fits(Nat.is_lt(p, L.pow2(n)), overflow)
      +e = Equal.trans(Nat, Word.to_nat(n, x), Nat.mod(p, L.pow2(n)), p, reduced, N.mod_eq_of_lt(p, L.pow2(n), fit))
      ((%zero : {Bool.or(_, Bool.not(Nat.is_lt(p, L.pow2(n)))) == False{} : Bool}
        Equal.sym(Bool, False{}, Bool.not(Nat.is_lt(p, L.pow2(n))), overflow)),
       (%e : exact(Word.to_nat(n, Ratio.round(n, Int.Int.udivmod.go(n, x, n, d))), _, dn)
        rounded(n, x, d, Int.Int.udivmod.go(n, x, n, d), pos, div_word(n, n, x, d, pos))))

def conversion(+n: Nat, +a: Word(n), +b: Word(n), +d: Word(n)) ->
  result(n, Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)), Word.to_nat(n, d), Ratio.convert(n, a, b, d)):
  +x = Word.mul(n, a, b)
  +ov = Bool.or(Bool.and(Bool.not(Int.Int.is_zero(n, b)), Bool.not(Int.Int.is_eq(n, Int.Int.div(n, False{}, x, b), a))), False{})
  product(Int.Int.is_zero(n, d), ov, n, Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)), d, x, word_zero_test(n, d), mul_overflow(n, a, b), L.word_mul_mod(n, a, b))

law value_exact:
  for +id: String
  for +currency: String
  for +num: String
  for +den: String
  for +start: String
  for +end: String
  for +a: Word(256n)
  for +b: Word(256n)
  for +d: Word(256n)
  for +read_num: {R.limit(num) == Some{b} : Maybe<&2, Word(256n)>}
  for +read_den: {R.limit(den) == Some{d} : Maybe<&2, Word(256n)>}
  result(256n, Nat.mul(Word.to_nat(256n, a), Word.to_nat(256n, b)), Word.to_nat(256n, d), Q.value(Q.Quote{id, currency, num, den, start, end}, a))

def value_exact(id, currency, num, den, start, end, a, b, d, read_num, read_den):
  +p = Nat.mul(Word.to_nat(256n, a), Word.to_nat(256n, b))
  +dn = Word.to_nat(256n, d)
  %Equal.sym(Maybe<&2, Word(256n)>, R.limit(num), Some{b}, read_num) : result(256n, p, dn, Q.ratio(_, R.limit(den), a))
  %Equal.sym(Maybe<&2, Word(256n)>, R.limit(den), Some{d}, read_den) : result(256n, p, dn, Q.ratio(Some{b}, _, a))
  conversion(256n, a, b, d)

