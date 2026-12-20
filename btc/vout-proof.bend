import Base
import ../spend/decimal-proof.bend as D
import ../spend/ledger-proof.bend as L
import ../spend/rules.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def quotient(+q: Nat, +d: Nat, small: N.lt(d, 10n)) -> {Nat.div(Nat.add(Nat.mul(q, 10n), d), 10n) == q : Nat}:
  %N.add_comm(d, Nat.mul(q, 10n)) : {Nat.div(_, 10n) == q : Nat}
  %N.add_mul_div_right_sym(d, q, 9n) : {_ == q : Nat}
  %Equal.sym(Nat, Nat.div(d, 10n), 0n, N.div_eq_zero_of_le(d, 9n, N.le_of_lt_succ(d, 9n, small))) : {Nat.add(_, q) == q : Nat}
  {==}

def product(+a: U32, +q: Nat, +e: {U32.to_nat(a) == q : Nat}, fit: N.lt(Nat.mul(q, 10n), W.pow2(32n))) ->
  {U32.to_nat(U32.mul(a, 10)) == Nat.mul(q, 10n) : Nat}:
  +m = Nat.mul(U32.to_nat(a), U32.to_nat(10))
  +eq = Equal.cong(Nat, Nat, x => Nat.mul(x, 10n), U32.to_nat(a), q, e)
  Equal.trans(Nat, U32.to_nat(U32.mul(a, 10)), m, Nat.mul(q, 10n),
    W.u32_mul_nat(a, 10, W.lt_rw(m, Nat.mul(q, 10n), W.pow2(32n), eq, fit)), eq)

def plus(+p: U32, +x: Nat, +u: U32, +d: Nat, +ep: {U32.to_nat(p) == x : Nat}, +ed: {U32.to_nat(u) == d : Nat}, fit: N.lt(Nat.add(x, d), W.pow2(32n))) ->
  {U32.to_nat(U32.add(p, u)) == Nat.add(x, d) : Nat}:
  %ep : {U32.to_nat(U32.add(p, u)) == Nat.add(_, d) : Nat}
  %ed : {U32.to_nat(U32.add(p, u)) == Nat.add(U32.to_nat(p), _) : Nat}
  W.u32_add_nat(p, u, W.lt_rw(Nat.add(U32.to_nat(p), U32.to_nat(u)), Nat.add(x, d), W.pow2(32n),
    (%ep : {Nat.add(U32.to_nat(p), U32.to_nat(u)) == Nat.add(_, d) : Nat}
     %ed : {Nat.add(U32.to_nat(p), U32.to_nat(u)) == Nat.add(U32.to_nat(p), _) : Nat}
     {==}), fit))

def read_if(+t: String, +a: U32, +v: U32, +n: Nat, +e: {U32.to_nat(v) == n : Nat},
  eq: {Nat.div(n, 10n) == U32.to_nat(a) : Nat}) ->
  {U32.read.if(t, v, U32.is_eq(U32.div(v, 10), a)) == U32.read.go(t, U32.from_nat(n)) : Maybe<&2, U32>}:
  +div = Equal.trans(Nat, U32.to_nat(U32.div(v, 10)), Nat.div(U32.to_nat(v), 10n), U32.to_nat(a), W.u32_div_nat(v, 10, {==}),
    (%Equal.sym(Nat, U32.to_nat(v), n, e) : {Nat.div(_, 10n) == U32.to_nat(a) : Nat}
     eq))
  %Equal.sym(Bool, U32.is_eq(U32.div(v, 10), a), Nat.is_eq(U32.to_nat(U32.div(v, 10)), U32.to_nat(a)), W.u32_is_eq_nat(U32.div(v, 10), a)) : {U32.read.if(t, v, _) == U32.read.go(t, U32.from_nat(n)) : Maybe<&2, U32>}
  %Equal.sym(Nat, U32.to_nat(U32.div(v, 10)), U32.to_nat(a), div) : {U32.read.if(t, v, Nat.is_eq(_, U32.to_nat(a))) == U32.read.go(t, U32.from_nat(n)) : Maybe<&2, U32>}
  %N.is_eq_refl_sym(U32.to_nat(a)) : {U32.read.if(t, v, _) == U32.read.go(t, U32.from_nat(n)) : Maybe<&2, U32>}
  %e : {U32.read.go(t, v) == U32.read.go(t, U32.from_nat(_)) : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, x => U32.read.go(t, x), v, U32.from_nat(U32.to_nat(v)), Equal.sym(U32, U32.from_nat(U32.to_nat(v)), v, W.u32_from_to_nat(v)))

def digit(+d: Nat) -> Type:
  {U32.to_nat(U32.sub(U32.from_nat(Nat.add(48n, d)), 48)) == d : Nat} &
  {Char.is_digit(D.time_digit(d)) == True{} : Bool} & {Char.is_eq(D.time_digit(d), ':') == False{} : Bool} &
  {D.time_digit(d) == D.digit(d) : Char}

def character(+d: Nat, small: N.lt(d, 10n)) -> digit(d):
  match d:
    case 0n: ({==}, {==}, {==}, {==})
    case 1n: ({==}, {==}, {==}, {==})
    case 2n: ({==}, {==}, {==}, {==})
    case 3n: ({==}, {==}, {==}, {==})
    case 4n: ({==}, {==}, {==}, {==})
    case 5n: ({==}, {==}, {==}, {==})
    case 6n: ({==}, {==}, {==}, {==})
    case 7n: ({==}, {==}, {==}, {==})
    case 8n: ({==}, {==}, {==}, {==})
    case 9n: ({==}, {==}, {==}, {==})
    case 10n+ +k: Empty.absurd(digit(10n+k), D.impossible(k, small))

def advance(+t: String, +a: U32, +u: U32, +q: Nat, +d: Nat, +e: {U32.to_nat(a) == q : Nat}, value: {U32.to_nat(u) == d : Nat},
  small: N.lt(d, 10n), +fit: N.lt(Nat.add(Nat.mul(q, 10n), d), W.pow2(32n))) ->
  {U32.read.if(t, U32.add(U32.mul(a, 10), u), U32.is_eq(U32.div(U32.add(U32.mul(a, 10), u), 10), a)) == U32.read.go(t, U32.from_nat(Nat.add(Nat.mul(q, 10n), d))) : Maybe<&2, U32>}:
  +p = product(a, q, e, N.lt_of_le_of_lt(Nat.mul(q, 10n), Nat.add(Nat.mul(q, 10n), d), W.pow2(32n), N.le_add_right(Nat.mul(q, 10n), d), fit))
  read_if(t, a, U32.add(U32.mul(a, 10), u), Nat.add(Nat.mul(q, 10n), d),
    plus(U32.mul(a, 10), Nat.mul(q, 10n), u, d, p, value, fit),
    Equal.trans(Nat, Nat.div(Nat.add(Nat.mul(q, 10n), d), 10n), q, U32.to_nat(a), quotient(q, d, small), Equal.sym(Nat, U32.to_nat(a), q, e)))

def step(+t: String, +q: Nat, +d: Nat, +small: N.lt(d, 10n), +fit: N.lt(Nat.add(Nat.mul(q, 10n), d), W.pow2(32n)), hd: digit(d)) ->
  {U32.read.go(SCon{D.time_digit(d), t}, U32.from_nat(q)) == U32.read.go(t, U32.from_nat(Nat.add(Nat.mul(q, 10n), d))) : Maybe<&2, U32>}:
  (value, _, _, _) = hd
  advance(t, U32.from_nat(q), U32.sub(U32.from_nat(Nat.add(48n, d)), 48), q, d,
    W.u32_to_from_nat(q, N.lt_of_le_of_lt(q, Nat.add(Nat.mul(q, 10n), d), W.pow2(32n), D.grow(q, d), fit)), value, small, fit)

def suffix(t: String) -> Type:
  {R.all(Char.is_digit, t) == True{} : Bool} & {L.word(':', t) == True{} : Bool}

def result(+s: String, t: String, n: Nat) -> Type:
  {R.decimal_text(s) == True{} : Bool} & {L.word(':', s) == True{} : Bool} &
  {U32.read(s) == U32.read.go(t, U32.from_nat(n)) : Maybe<&2, U32>}

def extend(+d: Nat, +t: String, hd: digit(d), h: suffix(t)) -> suffix(SCon{D.time_digit(d), t}):
  (_, num, safe, _) = hd
  (digits, word) = h
  (B.and_eq_true(Char.is_digit(D.time_digit(d)), R.all(Char.is_digit, t), num, digits),
   B.and_eq_true(Bool.not(Char.is_eq(D.time_digit(d), ':')), L.word(':', t), Equal.cong(Bool, Bool, Bool.not, Char.is_eq(D.time_digit(d), ':'), False{}, safe), word))

def first(+d: Nat, +t: String, +small: N.lt(d, 10n), hd: digit(d), start: D.start(d, 0n, t),
  fit: N.lt(Nat.add(Nat.mul(0n, 10n), d), W.pow2(32n)), h: suffix(t)) -> result(SCon{D.time_digit(d), t}, t, Nat.add(Nat.mul(0n, 10n), d)):
  (_, _, safe, eq) = hd
  (clean, _) = start
  (digits, word) = h
  ((%Equal.sym(Char, D.time_digit(d), D.digit(d), eq) : {R.decimal_text(SCon{_, t}) == True{} : Bool}
    Equal.trans(Bool, R.decimal_text(SCon{D.digit(d), t}), R.all(Char.is_digit, t), True{}, clean, digits)),
   B.and_eq_true(Bool.not(Char.is_eq(D.time_digit(d), ':')), L.word(':', t), Equal.cong(Bool, Bool, Bool.not, Char.is_eq(D.time_digit(d), ':'), False{}, safe), word),
   step(t, 0n, d, small, fit, character(d, small)))

def join(+s: String, +t: String, +q: Nat, +d: Nat, +small: N.lt(d, 10n), fit: N.lt(Nat.add(Nat.mul(q, 10n), d), W.pow2(32n)),
  ih: result(s, SCon{D.time_digit(d), t}, q)) -> result(s, t, Nat.add(Nat.mul(q, 10n), d)):
  (clean, safe, read) = ih
  (clean, safe, Equal.trans(Maybe<&2, U32>, U32.read(s), U32.read.go(SCon{D.time_digit(d), t}, U32.from_nat(q)), U32.read.go(t, U32.from_nat(Nat.add(Nat.mul(q, 10n), d))), read, step(t, q, d, small, fit, character(d, small))))

def finish(+g: Nat, +t: String, +q: Nat, +d: Nat, +small: N.lt(d, 10n),
  head: {Bool.or(Nat.is_lt(0n, Nat.add(Nat.mul(q, 10n), d)), String.is_empty(t)) == True{} : Bool},
  room: N.le(Nat.add(Nat.mul(q, 10n), d), g), +fit: N.lt(Nat.add(Nat.mul(q, 10n), d), W.pow2(32n)), h: suffix(t),
  recur: N.lt(0n, q) -> N.lt(q, g) -> N.lt(q, W.pow2(32n)) -> suffix(SCon{D.time_digit(d), t}) -> result(Nat.show.go(g, q, SCon{D.time_digit(d), t}), SCon{D.time_digit(d), t}, q)) ->
  result(Nat.show.fin(g, t, (D.time_digit(d), q)), t, Nat.add(Nat.mul(q, 10n), d)):
  match q:
    case 0n: first(d, t, small, character(d, small), D.first(d, 0n, t, small, head), fit, h)
    case 1n+ +p:
      +s : String = SCon{D.time_digit(d), t}
      +ok = N.lt_of_le_of_lt(1n+p, Nat.add(Nat.mul(1n+p, 10n), d), W.pow2(32n), D.grow(1n+p, d), fit)
      join(Nat.show.go(g, 1n+p, s), t, 1n+p, d, small, fit,
        recur({==}, D.time_fuel(g, p, d, room), ok, extend(d, t, character(d, small), h)))

def loop(+f: Nat, +n: Nat, +t: String, fuel: N.lt(n, f), head: {Bool.or(Nat.is_lt(0n, n), String.is_empty(t)) == True{} : Bool},
  fit: N.lt(n, W.pow2(32n)), h: suffix(t)) -> result(Nat.show.go(f, n, t), t, n):
  match f:
    case 0n: Empty.absurd(result(t, t, n), N.lt_zero(n)(fuel))
    case 1n+ +g:
      +q = Nat.div(n, 10n)
      +d = Nat.mod(n, 10n)
      +v = Nat.add(Nat.mul(q, 10n), d)
      +e = N.div_mod_eq(n, 9n)
      %Equal.sym(Nat & Nat, Nat.divmod(n, 10n), (q, d), D.pair(Nat.divmod(n, 10n))) : result(Nat.show.fin(g, t, Nat.show.put(_)), t, n)
      %e : result(Nat.show.fin(g, t, (D.time_digit(d), q)), t, _)
      finish(g, t, q, d, N.mod_lt(n, 9n),
        (%Equal.sym(Nat, v, n, e) : {Bool.or(Nat.is_lt(0n, _), String.is_empty(t)) == True{} : Bool}
         head),
        (%Equal.sym(Nat, v, n, e) : N.le(_, g)
         N.le_of_lt_succ(n, g, fuel)), W.lt_rw(v, n, W.pow2(32n), e, fit), h,
        pos => room => ok => tail => loop(g, q, SCon{D.time_digit(d), t}, room,
          (%Equal.sym(Bool, Nat.is_lt(0n, q), True{}, pos) : {Bool.or(_, False{}) == True{} : Bool}
           {==}), ok, tail))

def decimal(+n: Nat, fit: N.lt(n, W.pow2(32n))) -> result(Nat.show(n), "", n):
  loop(1n+n, n, "", N.lt_succ_self(n), B.or_true(Nat.is_lt(0n, n)), fit, ({==}, {==}))
