import Base
import ./facts.bend as F
import ./rules.bend as R
import ./quote-proof.bend as Q
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

# A nonempty decimal, built by appending digits on the right.
type Digits is Data:
  One{digit: Nat}
  More{prefix: Digits, digit: Nat}

def value(ds: Digits) -> Nat:
  match ds:
    case One{d}:
      d
    case More{p, d}:
      Nat.add(Nat.mul(value(p), 10n), d)

def valid(ds: Digits) -> Data:
  match ds:
    case One{d}:
      N.lt(d, 10n)
    case More{+p, d}:
      Sigma<&2, &2, valid(p), _ => Sigma<&2, &2, N.lt(0n, value(p)), _ => N.lt(d, 10n)>>

def digit(d: Nat) -> Char:
  I.Radix.digit(U32.from_nat(d))

def text(ds: Digits, t: String) -> String:
  match ds:
    case One{d}:
      SCon{digit(d), t}
    case More{p, d}:
      text(p, SCon{digit(d), t})

def grow(+p: Nat, +d: Nat) -> N.le(p, Nat.add(Nat.mul(p, 10n), d)):
  N.le_trans(p, Nat.mul(p, 10n), Nat.add(Nat.mul(p, 10n), d),
    (%N.mul_one(p) : N.le(_, Nat.mul(p, 10n))
     N.mul_le_mul_left(1n, 10n, p, {==})), N.le_add_right(Nat.mul(p, 10n), d))

# Adapted from bend-kit int/add-proof for the pinned hub types.
def carry_test(c: Bool, +r: Nat, +a: Nat, +b: Nat, +m: Nat,
  hr: N.lt(r, m), hb: N.lt(b, m),
  +e: {Nat.add(r, L.scale(c, m)) == Nat.add(a, b) : Nat}) ->
  {Nat.is_lt(r, a) == Bool.not(Nat.is_lt(Nat.add(a, b), m)) : Bool}:
  match c:
    case False{}:
      +eq = Equal.trans(Nat, r, Nat.add(r, 0n), Nat.add(a, b), N.add_zero_sym(r), e)
      +lt = L.lt_rw(Nat.add(a, b), r, m, Equal.sym(Nat, r, Nat.add(a, b), eq), hr)
      %Equal.sym(Bool, Nat.is_lt(Nat.add(a, b), m), True{}, lt) :
        {Nat.is_lt(r, a) == Bool.not(_) : Bool}
      %Equal.sym(Nat, r, Nat.add(a, b), eq) : {Nat.is_lt(_, a) == False{} : Bool}
      N.not_lt_of_le(a, Nat.add(a, b), N.le_add_right(a, b))
    case True{}:
      +lt = N.lt_of_add_lt_add_right(r, a, m,
        L.lt_rw(Nat.add(r, m), Nat.add(a, b), Nat.add(a, m), e, N.add_lt_add_left(b, m, a, hb)))
      +le : N.le(m, Nat.add(a, b)) = (
        %e : N.le(m, _)
        N.le_add_left(m, r)
      )
      %Equal.sym(Bool, Nat.is_lt(Nat.add(a, b), m), False{}, N.not_lt_of_le(m, Nat.add(a, b), le)) :
        {Nat.is_lt(r, a) == Bool.not(_) : Bool}
      lt

def word_add_overflow(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Cmp.is_lt(Word.cmp(n, Word.add(n, a, b), a)) ==
    Bool.not(Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n))) : Bool}:
  +res = Word.add(n, a, b)
  %Equal.sym(Cmp, Word.cmp(n, res, a), Nat.cmp(Word.to_nat(n, res), Word.to_nat(n, a)),
    L.word_cmp_nat(n, res, a)) : {Cmp.is_lt(_) ==
    Bool.not(Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n))) : Bool}
  carry_test(L.carry(n, a, b, False{}), Word.to_nat(n, res), Word.to_nat(n, a), Word.to_nat(n, b),
    L.pow2(n), L.word_to_nat_lt(n, res), L.word_to_nat_lt(n, b), L.word_adc_nat(n, a, b, False{}))

def exact(+n: Nat, m: Maybe<&2, Word(n)>, p: Nat) -> Data:
  match m:
    case None{}:
      N.le(L.pow2(n), p)
    case Some{w}:
      {Word.to_nat(n, w) == p : Nat}

def checked(fit: Bool, +n: Nat, +a: Word(n), +b: Word(n),
  +h: {Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n)) == fit : Bool}) ->
  exact(n, I.Int.checked(n, (Bool.not(fit), Word.add(n, a, b))), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  match fit:
    case True{}:
      L.word_add_nat(n, a, b, h)
    case False{}:
      N.le_of_not_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n), h)

def addition(+n: Nat, +a: Word(n), +b: Word(n)) ->
  exact(n, I.Int.checked(n, I.Int.add_ov(n, False{}, a, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  +sum = Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))
  +fit = Nat.is_lt(sum, L.pow2(n))
  %Equal.sym(Bool, Cmp.is_lt(Word.cmp(n, Word.add(n, a, b), a)), Bool.not(fit), word_add_overflow(n, a, b)) :
    exact(n, I.Int.checked(n, (_, Word.add(n, a, b))), sum)
  checked(fit, n, a, b, {==})

def high(n: Nat) -> {Word.to_nat(n, I.Int.bits(n, 0n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+ +p:
      Equal.cong(Nat, Nat, Nat.double, Word.to_nat(p, I.Int.bits(p, 0n)), 0n, high(p))

def ten(+n: Nat) -> {Word.to_nat(4n+n, I.Int.bits(4n+n, 10n)) == 10n : Nat}:
  %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 10n)) == Nat.double(1n+Nat.double(Nat.double(1n+Nat.double(_)))) : Nat}
  {==}

def mul_add(fit: Bool, +n: Nat, +mw: Word(n), +dw: Word(n), +p: Nat,
  +small: {Nat.is_lt(p, L.pow2(n)) == fit : Bool},
  +eq: {Word.to_nat(n, mw) == Nat.mod(p, L.pow2(n)) : Nat}) ->
  exact(n, I.Int.read.add(n, dw, (Bool.not(fit), mw)), Nat.add(p, Word.to_nat(n, dw))):
  match fit:
    case False{}:
      N.le_trans(L.pow2(n), p, Nat.add(p, Word.to_nat(n, dw)), N.le_of_not_lt(p, L.pow2(n), small), N.le_add_right(p, Word.to_nat(n, dw)))
    case True{}:
      +e = Equal.trans(Nat, Word.to_nat(n, mw), Nat.mod(p, L.pow2(n)), p, eq, N.mod_eq_of_lt(p, L.pow2(n), small))
      %e : exact(n, I.Int.checked(n, I.Int.add_ov(n, False{}, mw, dw)), Nat.add(_, Word.to_nat(n, dw)))
      addition(n, mw, dw)

def step(+n: Nat, +a: Word(n), +b: Word(n), +d: Word(n)) ->
  exact(n, I.Int.read.add(n, d, I.Int.mul_ov(n, False{}, a, b)), Nat.add(Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)), Word.to_nat(n, d))):
  +m = Word.mul(n, a, b)
  +p = Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b))
  +ov = Bool.or(Bool.and(Bool.not(I.Int.is_zero(n, b)), Bool.not(I.Int.is_eq(n, I.Int.div(n, False{}, m, b), a))), False{})
  %Equal.sym(Bool, ov, Bool.not(Nat.is_lt(p, L.pow2(n))), Q.mul_overflow(n, a, b)) :
    exact(n, I.Int.read.add(n, d, (_, m)), Nat.add(p, Word.to_nat(n, d)))
  mul_add(Nat.is_lt(p, L.pow2(n)), n, m, d, p, {==}, L.word_mul_mod(n, a, b))

def base(n: Nat) -> Word(n):
  I.Int.bits(n, 10n)

def scan(+n: Nat, t: String, m: Maybe<&2, Word(n)>) -> Maybe<&2, Word(n)>:
  I.Int.read.go(t, n, base(n), 10, m)

def advance(+n: Nat, +d: Nat, m: Maybe<&2, Word(n)>) -> Maybe<&2, Word(n)>:
  match m:
    case None{}:
      None{}
    case Some{w}:
      I.Int.read.add(n, I.Int.bits(n, d), I.Int.mul_ov(n, False{}, w, base(n)))

def fold(ds: Digits, +n: Nat) -> Maybe<&2, Word(n)>:
  match ds:
    case One{d}:
      advance(n, d, Some{Word.zero(n)})
    case More{p, d}:
      advance(n, d, fold(p, n))

def impossible(+k: Nat, h: N.lt(10n+k, 10n)) -> Empty:
  N.lt_irrefl(k)(N.lt_of_lt_of_le(k, 0n, k, h, N.zero_le(k)))

def bits(+d: Nat, +n: Nat, h: N.lt(d, 10n)) -> {Word.to_nat(4n+n, I.Int.bits(4n+n, d)) == d : Nat}:
  match d:
    case 0n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 0n)) == Nat.double(Nat.double(Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 1n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 1n)) == 1n+Nat.double(Nat.double(Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 2n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 2n)) == Nat.double(1n+Nat.double(Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 3n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 3n)) == 1n+Nat.double(1n+Nat.double(Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 4n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 4n)) == Nat.double(Nat.double(1n+Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 5n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 5n)) == 1n+Nat.double(Nat.double(1n+Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 6n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 6n)) == Nat.double(1n+Nat.double(1n+Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 7n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 7n)) == 1n+Nat.double(1n+Nat.double(1n+Nat.double(Nat.double(_)))) : Nat}
      {==}
    case 8n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 8n)) == Nat.double(Nat.double(Nat.double(1n+Nat.double(_)))) : Nat}
      {==}
    case 9n:
      %high(n) : {Word.to_nat(4n+n, I.Int.bits(4n+n, 9n)) == 1n+Nat.double(Nat.double(Nat.double(1n+Nat.double(_)))) : Nat}
      {==}
    case 10n+ +k:
      Empty.absurd({Word.to_nat(4n+n, I.Int.bits(4n+n, 10n+k)) == 10n+k : Nat}, impossible(k, h))

def pushed(+n: Nat, +d: Nat, +m: Maybe<&2, Word(n)>, +a: Nat, +ok: exact(n, m, a),
  +b: {Word.to_nat(n, base(n)) == 10n : Nat}, +e: {Word.to_nat(n, I.Int.bits(n, d)) == d : Nat}) ->
  exact(n, advance(n, d, m), Nat.add(Nat.mul(a, 10n), d)):
  match m:
    case None{}:
      N.le_trans(L.pow2(n), a, Nat.add(Nat.mul(a, 10n), d), ok, grow(a, d))
    case Some{+w}:
      %ok : exact(n, advance(n, d, Some{w}), Nat.add(Nat.mul(_, 10n), d))
      %b : exact(n, advance(n, d, Some{w}), Nat.add(Nat.mul(Word.to_nat(n, w), _), d))
      %e : exact(n, advance(n, d, Some{w}), Nat.add(Nat.mul(Word.to_nat(n, w), Word.to_nat(n, base(n))), _))
      step(n, w, base(n), I.Int.bits(n, d))

def numeric(+ds: Digits, +n: Nat, h: valid(ds)) -> exact(4n+n, fold(ds, 4n+n), value(ds)):
  match ds:
    case One{+d}:
      pushed(4n+n, d, Some{Word.zero(4n+n)}, 0n, L.word_zero_nat(4n+n), ten(n), bits(d, n, h))
    case More{+p, +d}:
      (hp, _, hd) = h
      pushed(4n+n, d, fold(p, 4n+n), value(p), numeric(p, n, hp), ten(n), bits(d, n, hd))

def denote(s: String, a: Nat) -> Nat:
  match s:
    case SNil{}:
      a
    case SCon{Chr{x}, t}:
      denote(t, Nat.add(Nat.mul(a, 10n), U32.to_nat(U32.sub(x, 48))))

def next(+n: Nat, +d: Nat, +t: String, +m: Maybe<&2, Word(n)>, +a: Nat) -> Type:
  {scan(n, SCon{digit(d), t}, m) == scan(n, t, advance(n, d, m)) : Maybe<&2, Word(n)>} &
  {denote(SCon{digit(d), t}, a) == denote(t, Nat.add(Nat.mul(a, 10n), d)) : Nat} &
  {Char.is_digit(digit(d)) == True{} : Bool}

def character(+d: Nat, +n: Nat, +t: String, +m: Maybe<&2, Word(n)>, +a: Nat, h: N.lt(d, 10n)) -> next(n, d, t, m, a):
  match d:
    case 0n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 1n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 2n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 3n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 4n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 5n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 6n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 7n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 8n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 9n:
      match m:
        case None{}:
          ({==}, {==}, {==})
        case Some{_}:
          ({==}, {==}, {==})
    case 10n+ +k:
      Empty.absurd(next(n, 10n+k, t, m, a), impossible(k, h))

def nonzero_head(+c: Char, +t: String) -> {Bool.and(Bool.or(String.eq(SCon{c, t}, "0"), True{}), R.all(Char.is_digit, t)) == R.all(Char.is_digit, t) : Bool}:
  %Equal.sym(Bool, Bool.or(String.eq(SCon{c, t}, "0"), True{}), True{}, B.or_true(String.eq(SCon{c, t}, "0"))) : {Bool.and(_, R.all(Char.is_digit, t)) == R.all(Char.is_digit, t) : Bool}
  {==}

def start(+d: Nat, +n: Nat, +t: String) -> Type:
  {R.decimal_text(SCon{digit(d), t}) == R.all(Char.is_digit, t) : Bool} &
  {I.Int.read(n, False{}, 10, SCon{digit(d), t}) == scan(n, SCon{digit(d), t}, Some{Word.zero(n)}) : Maybe<&2, Word(n)>}

def zero_start(+t: String, +n: Nat, h: {String.is_empty(t) == True{} : Bool}) -> start(0n, n, t):
  match t:
    case SNil{}:
      ({==}, {==})
    case SCon{+c, +s}:
      Empty.absurd(start(0n, n, SCon{c, s}), B.false_ne_true()(h))

def first(+d: Nat, +n: Nat, +t: String, h: N.lt(d, 10n), k: {Bool.or(Nat.is_lt(0n, d), String.is_empty(t)) == True{} : Bool}) -> start(d, n, t):
  match d:
    case 0n:
      zero_start(t, n, k)
    case 1n:
      (nonzero_head(digit(1n), t), {==})
    case 2n:
      (nonzero_head(digit(2n), t), {==})
    case 3n:
      (nonzero_head(digit(3n), t), {==})
    case 4n:
      (nonzero_head(digit(4n), t), {==})
    case 5n:
      (nonzero_head(digit(5n), t), {==})
    case 6n:
      (nonzero_head(digit(6n), t), {==})
    case 7n:
      (nonzero_head(digit(7n), t), {==})
    case 8n:
      (nonzero_head(digit(8n), t), {==})
    case 9n:
      (nonzero_head(digit(9n), t), {==})
    case 10n+ +j:
      Empty.absurd(start(10n+j, n, t), impossible(j, h))

def joined(+ds: Digits, +d: Nat, +n: Nat, +t: String, +m: Maybe<&2, Word(n)>, +a: Nat,
  before: {R.decimal_text(text(ds, t)) == True{} : Bool} &
    {I.Int.read(n, False{}, 10, text(ds, t)) == scan(n, SCon{digit(d), t}, m) : Maybe<&2, Word(n)>} &
    {denote(text(ds, t), 0n) == denote(SCon{digit(d), t}, a) : Nat},
  part: next(n, d, t, m, a)) ->
  {R.decimal_text(text(ds, t)) == True{} : Bool} &
  {I.Int.read(n, False{}, 10, text(ds, t)) == scan(n, t, advance(n, d, m)) : Maybe<&2, Word(n)>} &
  {denote(text(ds, t), 0n) == denote(t, Nat.add(Nat.mul(a, 10n), d)) : Nat}:
  (ok, seed, prev) = before
  (step, val, _) = part
  (ok, Equal.trans(Maybe<&2, Word(n)>, I.Int.read(n, False{}, 10, text(ds, t)), scan(n, SCon{digit(d), t}, m), scan(n, t, advance(n, d, m)), seed, step),
   Equal.trans(Nat, denote(text(ds, t), 0n), denote(SCon{digit(d), t}, a), denote(t, Nat.add(Nat.mul(a, 10n), d)), prev, val))

def seed(+d: Nat, +n: Nat, +t: String, init: start(d, n, t), tail: {R.all(Char.is_digit, t) == True{} : Bool}) ->
  {R.decimal_text(SCon{digit(d), t}) == True{} : Bool} &
  {I.Int.read(n, False{}, 10, SCon{digit(d), t}) == scan(n, SCon{digit(d), t}, Some{Word.zero(n)}) : Maybe<&2, Word(n)>} &
  {denote(SCon{digit(d), t}, 0n) == denote(SCon{digit(d), t}, 0n) : Nat}:
  (ok, e) = init
  (Equal.trans(Bool, R.decimal_text(SCon{digit(d), t}), R.all(Char.is_digit, t), True{}, ok, tail), e, {==})

def is_digit(+d: Nat, h: next(0n, d, "", None{}, 0n)) -> {Char.is_digit(digit(d)) == True{} : Bool}:
  (_, _, ok) = h
  ok

def bridge(+ds: Digits, +n: Nat, +t: String, +h: valid(ds),
  head: {Bool.or(Nat.is_lt(0n, value(ds)), String.is_empty(t)) == True{} : Bool}, tail: {R.all(Char.is_digit, t) == True{} : Bool}) ->
  {R.decimal_text(text(ds, t)) == True{} : Bool} &
  {I.Int.read(n, False{}, 10, text(ds, t)) == scan(n, t, fold(ds, n)) : Maybe<&2, Word(n)>} &
  {denote(text(ds, t), 0n) == denote(t, value(ds)) : Nat}:
  match ds:
    case One{+d}:
      joined(One{d}, d, n, t, Some{Word.zero(n)}, 0n, seed(d, n, t, first(d, n, t, h, head), tail), character(d, n, t, Some{Word.zero(n)}, 0n, h))
    case More{+p, +d}:
      (+hp, +pos, +hd) = h
      +s : String = SCon{digit(d), t}
      joined(More{p, d}, d, n, t, fold(p, n), value(p), bridge(p, n, s, hp,
        (%Equal.sym(Bool, Nat.is_lt(0n, value(p)), True{}, pos) : {Bool.or(_, String.is_empty(s)) == True{} : Bool}
         {==}), B.and_eq_true(Char.is_digit(digit(d)), R.all(Char.is_digit, t), is_digit(d, character(d, 0n, "", None{}, 0n, hd)), tail)),
        character(d, n, t, fold(p, n), value(p), hd))

def distinct(+a: Nat, +p: Nat, +d: Nat, small: N.lt(a, 10n), pos: N.lt(0n, p), e: {a == Nat.add(Nat.mul(p, 10n), d) : Nat}) -> Empty:
  +m = Nat.mul(p, 10n)
  +le : N.le(10n, m) = (
    %N.one_mul(10n) : N.le(_, m)
    N.mul_le_mul_right(1n, p, 10n, N.succ_le_of_lt(0n, p, pos)))
  N.lt_irrefl(10n)(N.lt_of_le_of_lt(10n, Nat.add(m, d), 10n, N.le_trans(10n, m, Nat.add(m, d), le, N.le_add_right(m, d)), L.lt_rw(Nat.add(m, d), a, 10n, Equal.sym(Nat, a, Nat.add(m, d), e), small)))

def unique(+a: Digits, +b: Digits, +ha: valid(a), +hb: valid(b), +e: {value(a) == value(b) : Nat}) -> {a == b : Digits}:
  match a b:
    case One{+x} One{+y}:
      Equal.cong(Nat, Digits, d => One{d}, x, y, e)
    case One{+x} More{+q, +y}:
      (_, pos, _) = hb
      Empty.absurd({One{x} == More{q, y} : Digits}, distinct(x, value(q), y, ha, pos, e))
    case More{+p, +x} One{+y}:
      (_, pos, _) = ha
      Empty.absurd({More{p, x} == One{y} : Digits}, distinct(y, value(p), x, hb, pos, Equal.sym(Nat, value(More{p, x}), y, e)))
    case More{+p, +x} More{+q, +y}:
      (+hp, _, +hx) = ha
      (+hq, _, +hy) = hb
      +v = value(More{q, y})
      +pe = Equal.trans(Nat, value(p), Nat.div(v, 10n), value(q), L.div_unique(10n, value(p), x, v, {==}, hx, e),
        Equal.sym(Nat, value(q), Nat.div(v, 10n), L.div_unique(10n, value(q), y, v, {==}, hy, {==})))
      +de = Equal.trans(Nat, x, Nat.mod(v, 10n), y, L.mod_unique(value(p), x, v, 10n, hx, e),
        Equal.sym(Nat, y, Nat.mod(v, 10n), L.mod_unique(value(q), y, v, 10n, hy, {==})))
      %unique(p, q, hp, hq, pe) : {More{p, x} == More{_, y} : Digits}
      %de : {More{p, x} == More{p, _} : Digits}
      {==}

def printed(+f: Nat, +v: Nat, +t: String, +s: String) -> Type:
  &ds:Digits -> valid(ds) & {value(ds) == v : Nat} & {text(ds, t) == s : String} & N.le(String.length(s), Nat.add(f, String.length(t)))

def more(+f: Nat, +q: Nat, +d: Nat, +t: String, +s: String, pos: N.lt(0n, q), hd: N.lt(d, 10n),
  prev: printed(f, q, SCon{digit(d), t}, s)) -> printed(1n+f, Nat.add(Nat.mul(q, 10n), d), t, s):
  (+ds, ok, +eq, shown, size) = prev
  (More{ds, d}, (ok, (%Equal.sym(Nat, value(ds), q, eq) : N.lt(0n, _)
    pos), hd),
    Equal.cong(Nat, Nat, v => Nat.add(Nat.mul(v, 10n), d), value(ds), q, eq), shown,
    (%N.add_succ(f, String.length(t)) : N.le(String.length(s), _)
     size))

def stop(f: Nat, +n: Nat, +b: Word(n), +t: String, qr: Word(n) & Word(n)) ->
  {I.Int.show.go(f, n, b, t, True{}, qr) == t : String}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      {==}

def enough(+f: Nat, +q: Nat, pos: N.lt(0n, q), small: N.lt(q, L.pow2(f))) -> N.lt(0n, f):
  match f:
    case 0n:
      N.lt_of_lt_of_le(0n, q, 0n, pos, N.le_of_lt_succ(q, 0n, small))
    case 1n+p:
      {==}

def half(+f: Nat, +q: Nat, +d: Nat, h: N.lt(Nat.add(Nat.mul(q, 10n), d), L.pow2(1n+f))) -> N.lt(q, L.pow2(f)):
  +m = Nat.mul(q, 10n)
  L.lt_of_double_lt(q, L.pow2(f), N.lt_of_le_of_lt(Nat.double(q), Nat.add(m, d), Nat.double(L.pow2(f)),
    (%N.double_eq_add_sym(q) : N.le(_, Nat.add(m, d))
     %N.mul_two(q) : N.le(_, Nat.add(m, d))
     N.le_trans(Nat.mul(q, 2n), m, Nat.add(m, d), N.mul_le_mul_left(2n, 10n, q, {==}), N.le_add_right(m, d))), h))

def finish(z: Bool, +f: Nat, +n: Nat, +q: Word(n), +d: Nat, +t: String,
  +test: {z == Nat.is_eq(Word.to_nat(n, q), 0n) : Bool}, +hd: N.lt(d, 10n),
  recur: N.lt(0n, Word.to_nat(n, q)) -> printed(f, Word.to_nat(n, q), SCon{digit(d), t},
    I.Int.show.go(f, n, base(n), SCon{digit(d), t}, False{}, I.Int.udivmod.go(n, q, n, base(n))))) ->
  printed(1n+f, Nat.add(Nat.mul(Word.to_nat(n, q), 10n), d), t,
    I.Int.show.go(f, n, base(n), SCon{digit(d), t}, z, I.Int.udivmod.go(n, q, n, base(n)))):
  match z:
    case True{}:
      +v = Word.to_nat(n, q)
      +s : String = SCon{digit(d), t}
      -qr = I.Int.udivmod.go(n, q, n, base(n))
      +eq = N.eq_of_is_eq(v, 0n, Equal.sym(Bool, True{}, Nat.is_eq(v, 0n), test))
      %Equal.sym(String, I.Int.show.go(f, n, base(n), s, True{}, qr), s, stop(f, n, base(n), s, I.Int.udivmod.go(n, q, n, base(n)))) : printed(1n+f, Nat.add(Nat.mul(v, 10n), d), t, _)
      %Equal.sym(Nat, v, 0n, eq) : printed(1n+f, Nat.add(Nat.mul(_, 10n), d), t, s)
      (One{d}, hd, {==}, {==}, N.succ_le_succ(String.length(t), Nat.add(f, String.length(t)), N.le_add_left(String.length(t), f)))
    case False{}:
      +v = Word.to_nat(n, q)
      +pos = Q.nonzero(v, Equal.sym(Bool, False{}, Nat.is_eq(v, 0n), test))
      more(f, v, d, t, I.Int.show.go(f, n, base(n), SCon{digit(d), t}, False{}, I.Int.udivmod.go(n, q, n, base(n))), pos, hd, recur(pos))

def division(+n: Nat, +a: Word(n), +b: {Word.to_nat(n, base(n)) == 10n : Nat}) ->
  Q.div_spec(n, n, a, base(n), I.Int.udivmod.go(n, a, n, base(n))):
  Q.div_word(n, n, a, base(n), (%Equal.sym(Nat, Word.to_nat(n, base(n)), 10n, b) : N.lt(0n, _)
    {==}))

def loop(+f: Nat, +n: Nat, +a: Word(n), +t: String, qr: Word(n) & Word(n), +b: {Word.to_nat(n, base(n)) == 10n : Nat},
  spec: Q.div_spec(n, n, a, base(n), qr), fuel: N.lt(0n, f), small: N.lt(Word.to_nat(n, a), L.pow2(f))) ->
  printed(f, Word.to_nat(n, a), t, I.Int.show.go(f, n, base(n), t, False{}, qr)):
  match f:
    case 0n:
      Empty.absurd(printed(0n, Word.to_nat(n, a), t, t), N.lt_zero(0n)(fuel))
    case 1n+ +g:
      (+q, +r) = qr
      (+eq, +hr) = spec
      +v = Word.to_nat(n, q)
      +d = Word.to_nat(n, r)
      +e : {Nat.add(Nat.mul(v, 10n), d) == Word.to_nat(n, a) : Nat} = (
        %b : {Nat.add(Nat.mul(v, _), d) == Word.to_nat(n, a) : Nat}
        eq)
      +bound = half(g, v, d, L.lt_rw(Nat.add(Nat.mul(v, 10n), d), Word.to_nat(n, a), L.pow2(1n+g), e, small))
      +s : String = SCon{digit(d), t}
      %e : printed(1n+g, _, t, I.Int.show.go(1n+g, n, base(n), t, False{}, (q, r)))
      finish(I.Int.is_zero(n, q), g, n, q, d, t, Q.word_zero_test(n, q), (%b : N.lt(d, _)
        hr), pos => loop(g, n, q, s, I.Int.udivmod.go(n, q, n, base(n)), b, division(n, q, b), enough(g, v, pos, bound), bound))

def output(+w: Word(256n)) -> printed(256n, Word.to_nat(256n, w), "", F.decimal(w)):
  loop(256n, 256n, w, "", I.Int.udivmod.go(256n, w, 256n, base(256n)), ten(252n), division(256n, w, ten(252n)), {==}, L.word_to_nat_lt(256n, w))

def canonical(+s: String) -> Type:
  &ds:Digits -> valid(ds) & {text(ds, "") == s : String}

def raw(+s: String) -> Maybe<&2, Word(256n)>:
  I.Int.read(256n, False{}, 10, s)

def decoded(+ds: Digits, ok: exact(256n, fold(ds, 256n), value(ds)),
  info: {R.decimal_text(text(ds, "")) == True{} : Bool} &
    {raw(text(ds, "")) == fold(ds, 256n) : Maybe<&2, Word(256n)>} &
    {denote(text(ds, ""), 0n) == value(ds) : Nat}) ->
  {R.decimal_text(text(ds, "")) == True{} : Bool} & exact(256n, raw(text(ds, "")), value(ds)) & {denote(text(ds, ""), 0n) == value(ds) : Nat}:
  (clean, read, val) = info
  (clean, (%Equal.sym(Maybe<&2, Word(256n)>, raw(text(ds, "")), fold(ds, 256n), read) : exact(256n, _, value(ds))
    ok), val)

def decode(+ds: Digits, +h: valid(ds)) ->
  {R.decimal_text(text(ds, "")) == True{} : Bool} & exact(256n, raw(text(ds, "")), value(ds)) & {denote(text(ds, ""), 0n) == value(ds) : Nat}:
  decoded(ds, numeric(ds, 252n, h), bridge(ds, 256n, "", h, B.or_true(Nat.is_lt(0n, value(ds))), {==}))

def clash(+a: Nat, +b: Nat, small: N.lt(a, b), big: N.le(b, a)) -> Empty:
  N.lt_irrefl(a)(N.lt_of_lt_of_le(a, b, a, small, big))

def same(+n: Nat, +m: Maybe<&2, Word(n)>, +w: Word(n), h: exact(n, m, Word.to_nat(n, w))) -> {m == Some{w} : Maybe<&2, Word(n)>}:
  match m:
    case None{}:
      Empty.absurd({None{} == Some{w} : Maybe<&2, Word(n)>}, clash(Word.to_nat(n, w), L.pow2(n), L.word_to_nat_lt(n, w), h))
    case Some{+v}:
      Equal.cong(Word(n), Maybe<&2, Word(n)>, x => Some{x}, v, w, L.word_to_nat_inj(n, v, w, h))

def allowed(+s: String, +w: Word(256n), clean: {R.decimal_text(s) == True{} : Bool},
  size: N.le(String.length(s), 256n), ok: exact(256n, raw(s), Word.to_nat(256n, w))) ->
  {R.limit(s) == Some{w} : Maybe<&2, Word(256n)>}:
  +test = Bool.and(R.decimal_text(s), Nat.is_le(String.length(s), 256n))
  %Equal.sym(Bool, test, True{}, B.and_eq_true(R.decimal_text(s), Nat.is_le(String.length(s), 256n), clean, size)) :
    {R.read_units(_, s) == Some{w} : Maybe<&2, Word(256n)>}
  same(256n, raw(s), w, ok)

def accept_output(+ds: Digits, +w: Word(256n), +e: {value(ds) == Word.to_nat(256n, w) : Nat}, size: N.le(String.length(text(ds, "")), 256n),
  info: {R.decimal_text(text(ds, "")) == True{} : Bool} & exact(256n, raw(text(ds, "")), value(ds)) & {denote(text(ds, ""), 0n) == value(ds) : Nat}) ->
  {R.limit(text(ds, "")) == Some{w} : Maybe<&2, Word(256n)>}:
  (clean, ok, _) = info
  allowed(text(ds, ""), w, clean, size, (%e : exact(256n, raw(text(ds, "")), _)
    ok))

def read_back(+w: Word(256n), cert: printed(256n, Word.to_nat(256n, w), "", F.decimal(w))) ->
  {R.limit(F.decimal(w)) == Some{w} : Maybe<&2, Word(256n)>}:
  (+ds, +ok, +e, +s, size) = cert
  %s : {R.limit(_) == Some{w} : Maybe<&2, Word(256n)>}
  accept_output(ds, w, e, (%Equal.sym(String, text(ds, ""), F.decimal(w), s) : N.le(String.length(_), 256n)
    size), decode(ds, ok))

law roundtrip:
  for +w: Word(256n)
  {R.limit(F.decimal(w)) == Some{w} : Maybe<&2, Word(256n)>}

def roundtrip(w):
  read_back(w, output(w))

def identical(+ds: Digits, +w: Word(256n), +h: valid(ds), +e: {Word.to_nat(256n, w) == value(ds) : Nat},
  cert: printed(256n, Word.to_nat(256n, w), "", F.decimal(w))) -> {F.decimal(w) == text(ds, "") : String}:
  (+other, +ok, +v, +s, _) = cert
  %s : {_ == text(ds, "") : String}
  Equal.cong(Digits, String, x => text(x, ""), other, ds, unique(other, ds, ok, h, Equal.trans(Nat, value(other), Word.to_nat(256n, w), value(ds), v, e)))

def result(+s: String) -> Type:
  &w:Word(256n) -> {R.limit(s) == Some{w} : Maybe<&2, Word(256n)>} & {Word.to_nat(256n, w) == denote(s, 0n) : Nat} & {F.decimal(w) == s : String}

def recover(+n: Nat, +m: Maybe<&2, Word(n)>, +v: Nat, ok: exact(n, m, v), small: N.lt(v, L.pow2(n)),
  -A: Type, send: @w:Word(n) -> {Word.to_nat(n, w) == v : Nat} -> A) -> A:
  match m:
    case None{}:
      Empty.absurd(A, clash(v, L.pow2(n), small, ok))
    case Some{+w}:
      send(w, ok)

def within(+ds: Digits, +h: valid(ds), +val: {denote(text(ds, ""), 0n) == value(ds) : Nat},
  +w: Word(256n), +ok: {Word.to_nat(256n, w) == value(ds) : Nat}) -> result(text(ds, "")):
  +show = identical(ds, w, h, ok, output(w))
  (w, (%show : {R.limit(_) == Some{w} : Maybe<&2, Word(256n)>}
    roundtrip(w)), Equal.trans(Nat, Word.to_nat(256n, w), value(ds), denote(text(ds, ""), 0n), ok, Equal.sym(Nat, denote(text(ds, ""), 0n), value(ds), val)), show)

def meaning(+ds: Digits,
  info: {R.decimal_text(text(ds, "")) == True{} : Bool} & exact(256n, raw(text(ds, "")), value(ds)) & {denote(text(ds, ""), 0n) == value(ds) : Nat}) ->
  {denote(text(ds, ""), 0n) == value(ds) : Nat}:
  (_, _, val) = info
  val

def bounded(+ds: Digits, +h: valid(ds), +val: {denote(text(ds, ""), 0n) == value(ds) : Nat},
  small: N.lt(denote(text(ds, ""), 0n), L.pow2(256n))) -> result(text(ds, "")):
  recover(256n, fold(ds, 256n), value(ds), numeric(ds, 252n, h),
    L.lt_rw(value(ds), denote(text(ds, ""), 0n), L.pow2(256n), Equal.sym(Nat, denote(text(ds, ""), 0n), value(ds), val), small),
    result(text(ds, "")), w => e => within(ds, h, val, w, e))

law read_exact:
  for +s: String
  for digits: canonical(s)
  for small: N.lt(denote(s, 0n), L.pow2(256n))
  result(s)

def read_exact(s, digits, small):
  (+ds, +h, +e) = digits
  %e : result(_)
  bounded(ds, h, meaning(ds, decode(ds, h)), (%Equal.sym(String, text(ds, ""), s, e) : N.lt(denote(_, 0n), L.pow2(256n))
    small))

def reject(+n: Nat, +m: Maybe<&2, Word(n)>, +v: Nat, +ok: exact(n, m, v), big: N.le(L.pow2(n), v)) ->
  {m == None{} : Maybe<&2, Word(n)>}:
  match m:
    case None{}:
      {==}
    case Some{+w}:
      Empty.absurd({Some{w} == None{} : Maybe<&2, Word(n)>}, clash(v, L.pow2(n),
        L.lt_rw(v, Word.to_nat(n, w), L.pow2(n), Equal.sym(Nat, Word.to_nat(n, w), v, ok), L.word_to_nat_lt(n, w)), big))

def refused(test: Bool, +s: String, e: {raw(s) == None{} : Maybe<&2, Word(256n)>}) ->
  {R.read_units(test, s) == None{} : Maybe<&2, Word(256n)>}:
  match test:
    case False{}:
      {==}
    case True{}:
      e

def raw_exact(+ds: Digits,
  info: {R.decimal_text(text(ds, "")) == True{} : Bool} & exact(256n, raw(text(ds, "")), value(ds)) & {denote(text(ds, ""), 0n) == value(ds) : Nat}) ->
  exact(256n, raw(text(ds, "")), value(ds)):
  (_, ok, _) = info
  ok

def too_large(+ds: Digits, +h: valid(ds), +val: {denote(text(ds, ""), 0n) == value(ds) : Nat},
  big: N.le(L.pow2(256n), denote(text(ds, ""), 0n))) -> {R.limit(text(ds, "")) == None{} : Maybe<&2, Word(256n)>}:
  +s = text(ds, "")
  refused(Bool.and(R.decimal_text(s), Nat.is_le(String.length(s), 256n)), s,
    reject(256n, raw(s), value(ds), raw_exact(ds, decode(ds, h)), (%val : N.le(L.pow2(256n), _)
      big)))

law overflow:
  for +s: String
  for digits: canonical(s)
  for big: N.le(L.pow2(256n), denote(s, 0n))
  {R.limit(s) == None{} : Maybe<&2, Word(256n)>}

def overflow(s, digits, big):
  (+ds, +h, +e) = digits
  %e : {R.limit(_) == None{} : Maybe<&2, Word(256n)>}
  too_large(ds, h, meaning(ds, decode(ds, h)), (%Equal.sym(String, text(ds, ""), s, e) : N.le(L.pow2(256n), denote(_, 0n))
    big))

# Ledger time uses the separate Base codec. Its ten-digit limit implies Nat.read.fits.
def time_digit(d: Nat) -> Char:
  Chr{U32.from_nat(Nat.add(48n, d))}

def time_step(+d: Nat, +q: Nat, +t: String, h: N.lt(d, 10n)) ->
  {Nat.read.go(SCon{time_digit(d), t}, q) == Nat.read.go(t, Nat.add(Nat.mul(q, 10n), d)) : Maybe<&2, Nat>}:
  match d:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n+ +k:
      Empty.absurd({Nat.read.go(SCon{time_digit(10n+k), t}, q) == Nat.read.go(t, Nat.add(Nat.mul(q, 10n), 10n+k)) : Maybe<&2, Nat>}, impossible(k, h))

def short(+s: String, h: N.le(String.length(s), 10n)) -> {Nat.read.gate(s, Nat.read.fits(s)) == Nat.read.go(s, 0n) : Maybe<&2, Nat>}:
  +n = String.length(s)
  +small = N.lt_of_le_of_lt(n, 10n, 15n, h, {==})
  %Equal.sym(Bool, Nat.is_lt(n, 15n), True{}, small) : {Nat.read.gate(s, Bool.or(_, Bool.and(Nat.is_eq(n, 15n), String.is_le(s, "281474976710655")))) == Nat.read.go(s, 0n) : Maybe<&2, Nat>}
  {==}

def timed(+s: String, +t: String, +n: Nat) -> Type:
  N.le(String.length(s), 10n) -> {Nat.read(s) == Nat.read.go(t, n) : Maybe<&2, Nat>}

def zero_time(+t: String, empty: {String.is_empty(t) == True{} : Bool}) -> timed(SCon{'0', t}, t, 0n):
  match t:
    case SNil{}:
      _ => {==}
    case SCon{+c, +s}:
      Empty.absurd(timed(SCon{'0', SCon{c, s}}, SCon{c, s}, 0n), B.false_ne_true()(empty))

def time_first(+d: Nat, +t: String, hd: N.lt(d, 10n), head: {Bool.or(Nat.is_lt(0n, d), String.is_empty(t)) == True{} : Bool}) ->
  timed(SCon{time_digit(d), t}, t, d):
  match d:
    case 0n:
      zero_time(t, head)
    case 1n:
      size => short(SCon{'1', t}, size)
    case 2n:
      size => short(SCon{'2', t}, size)
    case 3n:
      size => short(SCon{'3', t}, size)
    case 4n:
      size => short(SCon{'4', t}, size)
    case 5n:
      size => short(SCon{'5', t}, size)
    case 6n:
      size => short(SCon{'6', t}, size)
    case 7n:
      size => short(SCon{'7', t}, size)
    case 8n:
      size => short(SCon{'8', t}, size)
    case 9n:
      size => short(SCon{'9', t}, size)
    case 10n+ +k:
      Empty.absurd(timed(SCon{time_digit(10n+k), t}, t, 10n+k), impossible(k, hd))

def time_fuel(+g: Nat, +q: Nat, +d: Nat, h: N.le(Nat.add(Nat.mul(1n+q, 10n), d), g)) -> N.lt(1n+q, g):
  +p = Nat.mul(1n+q, 10n)
  N.lt_of_lt_of_le(1n+q, p, g, (%N.mul_one(1n+q) : N.lt(_, p)
    N.mul_lt_mul_of_pos_left(1n, 10n, q, {==})),
    N.le_trans(p, Nat.add(p, d), g, N.le_add_right(p, d), h))

def time_fin(+g: Nat, +t: String, +q: Nat, +d: Nat, hd: N.lt(d, 10n),
  head: {Bool.or(Nat.is_lt(0n, Nat.add(Nat.mul(q, 10n), d)), String.is_empty(t)) == True{} : Bool},
  room: N.le(Nat.add(Nat.mul(q, 10n), d), g),
  recur: N.lt(0n, q) -> N.lt(q, g) -> timed(Nat.show.go(g, q, SCon{time_digit(d), t}), SCon{time_digit(d), t}, q)) ->
  timed(Nat.show.fin(g, t, (time_digit(d), q)), t, Nat.add(Nat.mul(q, 10n), d)):
  match q:
    case 0n:
      time_first(d, t, hd, head)
    case 1n+ +p:
      +s : String = SCon{time_digit(d), t}
      size => Equal.trans(Maybe<&2, Nat>, Nat.read(Nat.show.go(g, 1n+p, s)), Nat.read.go(s, 1n+p), Nat.read.go(t, Nat.add(Nat.mul(1n+p, 10n), d)),
        recur({==}, time_fuel(g, p, d, room))(size), time_step(d, 1n+p, t, hd))

def pair(p: Nat & Nat) -> {p == (Pair.fst(Nat, Nat, p), Pair.snd(Nat, Nat, p)) : Nat & Nat}:
  (a, b) = p
  {==}

def time_loop(+f: Nat, +n: Nat, +t: String, fuel: N.lt(n, f), head: {Bool.or(Nat.is_lt(0n, n), String.is_empty(t)) == True{} : Bool}) ->
  timed(Nat.show.go(f, n, t), t, n):
  match f:
    case 0n:
      Empty.absurd(timed(t, t, n), N.lt_zero(n)(fuel))
    case 1n+ +g:
      +q = Nat.div(n, 10n)
      +d = Nat.mod(n, 10n)
      +v = Nat.add(Nat.mul(q, 10n), d)
      +e = N.div_mod_eq(n, 9n)
      %Equal.sym(Nat & Nat, Nat.divmod(n, 10n), (q, d), pair(Nat.divmod(n, 10n))) : timed(Nat.show.fin(g, t, Nat.show.put(_)), t, n)
      %e : timed(Nat.show.fin(g, t, (time_digit(d), q)), t, _)
      time_fin(g, t, q, d, N.mod_lt(n, 9n),
        (%Equal.sym(Nat, v, n, e) : {Bool.or(Nat.is_lt(0n, _), String.is_empty(t)) == True{} : Bool}
         head),
        (%Equal.sym(Nat, v, n, e) : N.le(_, g)
         N.le_of_lt_succ(n, g, fuel)),
        pos => small => time_loop(g, q, SCon{time_digit(d), t}, small, (%Equal.sym(Bool, Nat.is_lt(0n, q), True{}, pos) : {Bool.or(_, False{}) == True{} : Bool}
          {==})))

def timestamp(+n: Nat, small: N.le(String.length(Nat.show(n)), 10n)) -> {Nat.read(Nat.show(n)) == Some{n} : Maybe<&2, Nat>}:
  time_loop(1n+n, n, "", N.lt_succ_self(n), B.or_true(Nat.is_lt(0n, n)))(small)

