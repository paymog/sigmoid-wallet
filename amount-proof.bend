import Base
import ./amount.bend as R
import ./amount-math.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def carry.step(+p: Nat, +a: Nat, proof:
    {M.little(R.carry_digits(p, Nat.div(a, 10n)), 10n) == Nat.div(a, 10n) : Nat} & M.bounded(R.carry_digits(p, Nat.div(a, 10n)), 10n)) ->
  {Nat.add(Nat.mod(a, 10n), Nat.mul(10n, M.little(R.carry_digits(p, Nat.div(a, 10n)), 10n))) == a : Nat} &
  M.bounded(Nat.mod(a, 10n) <> R.carry_digits(p, Nat.div(a, 10n)), 10n):
  (eq, valid) = proof
  +q = Nat.div(a, 10n)
  +r = Nat.mod(a, 10n)
  ((%Equal.sym(Nat, M.little(R.carry_digits(p, q), 10n), q, eq) : {Nat.add(r, Nat.mul(10n, _)) == a : Nat}; M.rem_value(a)),
    (N.mod_lt(a, 9n), valid))

def carry(+f: Nat, +x: Nat, h: N.lt(x, M.pow10(f))) ->
  {M.little(R.carry_digits(f, x), 10n) == x : Nat} & M.bounded(R.carry_digits(f, x), 10n):
  match f x:
    case 0n 0n:
      ({==}, Unit{})
    case 0n 1n+ +p:
      Empty.absurd({M.little(R.carry_digits(0n, 1n+p), 10n) == 1n+p : Nat} & M.bounded(R.carry_digits(0n, 1n+p), 10n),
        N.lt_irrefl(p)(N.lt_of_lt_of_le(p, 0n, p, h, N.zero_le(p))))
    case 1n+p 0n:
      ({==}, Unit{})
    case 1n+ +p 1n+ +k:
      +a = {1n+k : Nat}
      +q = Nat.div(a, 10n)
      carry.step(p, a, carry(p, q, M.div_below(a, M.pow10(p), 10n, h)))

def multiply.step(+d: Nat, +rest: M.Octets, +c: Nat, proof:
    {M.little(R.multiply_digits(rest, Nat.div(Nat.add(Nat.mul(d, 256n), c), 10n)), 10n) ==
      Nat.add(Nat.mul(256n, M.little(rest, 10n)), Nat.div(Nat.add(Nat.mul(d, 256n), c), 10n)) : Nat} &
    M.bounded(R.multiply_digits(rest, Nat.div(Nat.add(Nat.mul(d, 256n), c), 10n)), 10n)) ->
  {M.little(R.multiply_digits(d <> rest, c), 10n) == Nat.add(Nat.mul(256n, M.little(d <> rest, 10n)), c) : Nat} &
  M.bounded(R.multiply_digits(d <> rest, c), 10n):
  (eq, valid) = proof
  +x = Nat.add(Nat.mul(d, 256n), c)
  +q = Nat.div(x, 10n)
  +v = M.little(rest, 10n)
  ((%Equal.sym(Nat, M.little(R.multiply_digits(rest, q), 10n), Nat.add(Nat.mul(256n, v), q), eq) :
      {Nat.add(Nat.mod(x, 10n), Nat.mul(10n, _)) == Nat.add(Nat.mul(256n, Nat.add(d, Nat.mul(10n, v))), c) : Nat};
      M.digit_mul(256n, d, c, v)),
    (N.mod_lt(x, 9n), valid))

def multiply(+ds: M.Octets, +c: Nat, hd: M.bounded(ds, 10n), hc: N.lt(c, 256n)) ->
  {M.little(R.multiply_digits(ds, c), 10n) == Nat.add(Nat.mul(256n, M.little(ds, 10n)), c) : Nat} &
  M.bounded(R.multiply_digits(ds, c), 10n):
  match ds:
    case Nil{}:
      carry(3n, c, N.lt_of_lt_of_le(c, 256n, M.pow10(3n), hc, {==}))
    case Con{+d, +rest}:
      (ok, tail) = hd
      +x = Nat.add(Nat.mul(d, 256n), c)
      +q = Nat.div(x, 10n)
      multiply.step(d, rest, c, multiply(rest, q, tail, M.carry_below(256n, d, c, ok, hc)))

def digits.step(+rest: M.Octets, +ds: M.Octets, +b: Nat,
    step: {M.little(R.multiply_digits(ds, b), 10n) == Nat.add(Nat.mul(256n, M.little(ds, 10n)), b) : Nat},
    proof: {M.little(R.decimal_digits(rest, R.multiply_digits(ds, b)), 10n) ==
      M.big(rest, 256n, M.little(R.multiply_digits(ds, b), 10n)) : Nat} &
      M.bounded(R.decimal_digits(rest, R.multiply_digits(ds, b)), 10n)) ->
  {M.little(R.decimal_digits(b <> rest, ds), 10n) == M.big(b <> rest, 256n, M.little(ds, 10n)) : Nat} &
  M.bounded(R.decimal_digits(b <> rest, ds), 10n):
  (eq, valid) = proof
  ((%step : {M.little(R.decimal_digits(rest, R.multiply_digits(ds, b)), 10n) == M.big(rest, 256n, _) : Nat}; eq), valid)

def digits.next(+rest: M.Octets, +ds: M.Octets, +b: Nat,
    proof: {M.little(R.multiply_digits(ds, b), 10n) == Nat.add(Nat.mul(256n, M.little(ds, 10n)), b) : Nat} &
      M.bounded(R.multiply_digits(ds, b), 10n),
    k: M.bounded(R.multiply_digits(ds, b), 10n) ->
      ({M.little(R.decimal_digits(rest, R.multiply_digits(ds, b)), 10n) ==
        M.big(rest, 256n, M.little(R.multiply_digits(ds, b), 10n)) : Nat} &
       M.bounded(R.decimal_digits(rest, R.multiply_digits(ds, b)), 10n))) ->
  {M.little(R.decimal_digits(b <> rest, ds), 10n) == M.big(b <> rest, 256n, M.little(ds, 10n)) : Nat} &
  M.bounded(R.decimal_digits(b <> rest, ds), 10n):
  (step, valid) = proof
  digits.step(rest, ds, b, step, k(valid))

def digits(+xs: M.Octets, +ds: M.Octets, hx: M.bounded(xs, 256n), hd: M.bounded(ds, 10n)) ->
  {M.little(R.decimal_digits(xs, ds), 10n) == M.big(xs, 256n, M.little(ds, 10n)) : Nat} &
  M.bounded(R.decimal_digits(xs, ds), 10n):
  match xs:
    case Nil{}:
      ({==}, hd)
    case Con{+b, +rest}:
      (head, tail) = hx
      digits.next(rest, ds, b, multiply(ds, b, hd, head),
        valid => digits(rest, R.multiply_digits(ds, b), tail, valid))

def decimal.digits(+xs: M.Octets, hx: M.bounded(xs, 256n)) ->
  {M.little(R.decimal_digits(xs, [0n]), 10n) == M.big(xs, 256n, 0n) : Nat} & M.bounded(R.decimal_digits(xs, [0n]), 10n):
  digits(xs, [0n], hx, ({==}, Unit{}))

def digit(c: U32) -> Maybe<&2, Nat>:
  match c:
    case 48: Some{0n}
    case 49: Some{1n}
    case 50: Some{2n}
    case 51: Some{3n}
    case 52: Some{4n}
    case 53: Some{5n}
    case 54: Some{6n}
    case 55: Some{7n}
    case 56: Some{8n}
    case 57: Some{9n}
    case _: None{}

def ascii(+d: Nat, h: N.lt(d, 10n)) -> {digit(U32.from_nat(48n+d)) == Some{d} : Maybe<&2, Nat>}:
  match d:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n+ +p:
      Empty.absurd({digit(U32.from_nat(48n+10n+p)) == Some{10n+p} : Maybe<&2, Nat>},
        N.lt_irrefl(p)(N.lt_of_lt_of_le(p, 0n, p, h, N.zero_le(p))))

def scan(s: String, acc: M.Octets) -> Maybe<&2, M.Octets>:
  match s:
    case SNil{}:
      Some{acc}
    case SCon{Chr{c}, rest}:
      Maybe.bind(&2, Nat, M.Octets, digit(c), d => scan(rest, d <> acc))

def scan.render(+ds: M.Octets, +s: String, +acc: M.Octets, h: M.bounded(ds, 10n)) ->
  {scan(R.decimal_string(ds, s), acc) == scan(s, List.append(&2, Nat, ds, acc)) : Maybe<&2, M.Octets>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +rest}:
      (head, tail) = h
      +c = U32.from_nat(48n+d)
      +suffix = List.append(&2, Nat, rest, acc)
      Equal.trans(Maybe<&2, M.Octets>, scan(R.decimal_string(rest, SCon{Chr{c}, s}), acc),
        scan(SCon{Chr{c}, s}, suffix), scan(s, d <> suffix),
        scan.render(rest, SCon{Chr{c}, s}, acc, tail),
        (%Equal.sym(Maybe<&2, Nat>, digit(c), Some{d}, ascii(d, head)) :
          {Maybe.bind(&2, Nat, M.Octets, _, n => scan(s, n <> suffix)) == scan(s, d <> suffix) : Maybe<&2, M.Octets>}; {==}))

def append.empty(+ds: M.Octets) -> {List.append(&2, Nat, ds, []) == ds : M.Octets}:
  match ds:
    case Nil{}: {==}
    case Con{+d, +rest}:
      Equal.cong(M.Octets, M.Octets, xs => d <> xs, List.append(&2, Nat, rest, []), rest, append.empty(rest))

def value(s: String) -> Maybe<&2, Nat>:
  Maybe.map(&2, M.Octets, Nat, ds => M.little(ds, 10n), scan(s, []))

def value.render(+ds: M.Octets, h: M.bounded(ds, 10n)) ->
  {value(R.decimal_string(ds, "")) == Some{M.little(ds, 10n)} : Maybe<&2, Nat>}:
  %Equal.sym(Maybe<&2, M.Octets>, scan(R.decimal_string(ds, ""), []), Some{List.append(&2, Nat, ds, [])}, scan.render(ds, "", [], h)) :
    {Maybe.map(&2, M.Octets, Nat, xs => M.little(xs, 10n), _) == Some{M.little(ds, 10n)} : Maybe<&2, Nat>}
  Equal.cong(M.Octets, Maybe<&2, Nat>, xs => Some{M.little(xs, 10n)}, List.append(&2, Nat, ds, []), ds, append.empty(ds))

def scan.value(s: String, acc: M.Octets) -> Maybe<&2, Nat>:
  Maybe.map(&2, M.Octets, Nat, ds => M.little(ds, 10n), scan(s, acc))

def scan.congruent.step(d: Maybe<&2, Nat>, +s: String, +a: M.Octets, +b: M.Octets,
    k: @+n: Nat -> {scan.value(s, n <> a) == scan.value(s, n <> b) : Maybe<&2, Nat>}) ->
  {Maybe.map(&2, M.Octets, Nat, ds => M.little(ds, 10n), Maybe.bind(&2, Nat, M.Octets, d, n => scan(s, n <> a))) ==
   Maybe.map(&2, M.Octets, Nat, ds => M.little(ds, 10n), Maybe.bind(&2, Nat, M.Octets, d, n => scan(s, n <> b))) : Maybe<&2, Nat>}:
  match d:
    case None{}: {==}
    case Some{+n}: k(n)

def scan.congruent(+s: String, +a: M.Octets, +b: M.Octets, e: {M.little(a, 10n) == M.little(b, 10n) : Nat}) ->
  {scan.value(s, a) == scan.value(s, b) : Maybe<&2, Nat>}:
  match s:
    case SNil{}:
      Equal.cong(Nat, Maybe<&2, Nat>, n => Some{n}, M.little(a, 10n), M.little(b, 10n), e)
    case SCon{Chr{c}, +rest}:
      scan.congruent.step(digit(c), rest, a, b,
        +n => scan.congruent(rest, n <> a, n <> b,
          Equal.cong(Nat, Nat, v => Nat.add(n, Nat.mul(10n, v)), M.little(a, 10n), M.little(b, 10n), e)))

def trim.value.step(zero: Bool, +c: U32, +s: String, e: {U32.is_eq(c, 48) == zero : Bool},
    rest: {value(R.trim(s)) == value(s) : Maybe<&2, Nat>}) ->
  {value(R.trim.step(zero, c, s, _ => R.trim(s))) == value(SCon{Chr{c}, s}) : Maybe<&2, Nat>}:
  match zero:
    case False{}:
      {==}
    case True{}:
      +eq = L.u32_to_nat_inj(c, 48, N.eq_of_is_eq(U32.to_nat(c), U32.to_nat(48), (%L.u32_is_eq_nat(c, 48) : {_ == True{} : Bool}; e)))
      %Equal.sym(U32, c, 48, eq) : {value(R.trim(s)) == value(SCon{Chr{_}, s}) : Maybe<&2, Nat>}
      Equal.trans(Maybe<&2, Nat>, value(R.trim(s)), scan.value(s, []), scan.value(s, [0n]), rest, scan.congruent(s, [], [0n], {==}))

def trim.value(+s: String) -> {value(R.trim(s)) == value(s) : Maybe<&2, Nat>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +rest}:
      trim.value.step(U32.is_eq(c, 48), c, rest, {==}, trim.value(rest))

def canonical(s: String) -> Type:
  match s:
    case SNil{}: Empty
    case SCon{Chr{_}, SNil{}}: Unit
    case SCon{Chr{c}, SCon{_, _}}: {U32.is_eq(c, 48) == False{} : Bool}

def canonical.cons(+c: U32, s: String, e: {U32.is_eq(c, 48) == False{} : Bool}) ->
  canonical(SCon{Chr{c}, s}):
  match s:
    case SNil{}: Unit{}
    case SCon{_, _}: e

def trim.canonical.step(zero: Bool, +c: U32, +s: String, e: {U32.is_eq(c, 48) == zero : Bool},
    rest: canonical(R.trim(s))) -> canonical(R.trim.step(zero, c, s, _ => R.trim(s))):
  match zero:
    case False{}: canonical.cons(c, s, e)
    case True{}: rest

def trim.canonical(+s: String) -> canonical(R.trim(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{+c}, +rest}:
      trim.canonical.step(U32.is_eq(c, 48), c, rest, {==}, trim.canonical(rest))

def decimal.canonical(xs: M.Octets) -> canonical(R.decimal(xs)):
  trim.canonical(R.decimal_string(R.decimal_digits(xs, [0n]), ""))

def exact(+xs: M.Octets, proof: {M.little(R.decimal_digits(xs, [0n]), 10n) == M.big(xs, 256n, 0n) : Nat} &
    M.bounded(R.decimal_digits(xs, [0n]), 10n)) ->
  {value(R.decimal(xs)) == Some{M.big(xs, 256n, 0n)} : Maybe<&2, Nat>}:
  (numeric, valid) = proof
  %numeric : {value(R.decimal(xs)) == Some{_} : Maybe<&2, Nat>}
  +s = R.decimal_string(R.decimal_digits(xs, [0n]), "")
  Equal.trans(Maybe<&2, Nat>, value(R.trim(s)), value(s), Some{M.little(R.decimal_digits(xs, [0n]), 10n)},
    trim.value(s), value.render(R.decimal_digits(xs, [0n]), valid))

def decimal(+xs: M.Octets, h: M.bounded(xs, 256n)) ->
  {value(R.decimal(xs)) == Some{M.big(xs, 256n, 0n)} : Maybe<&2, Nat>}:
  exact(xs, decimal.digits(xs, h))
