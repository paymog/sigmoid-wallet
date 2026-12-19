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
  spec: div_spec(n, n, p, d, qr)) -> exact(Word.to_nat(n, Q.round(n, qr)), Word.to_nat(n, p), Word.to_nat(n, d)):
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
  result(n, p, Word.to_nat(n, d), Q.divide(n, z, Int.Int.checked(n, (ov, x)), d)):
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
       (%e : exact(Word.to_nat(n, Q.round(n, Int.Int.udivmod.go(n, x, n, d))), _, dn)
        rounded(n, x, d, Int.Int.udivmod.go(n, x, n, d), pos, div_word(n, n, x, d, pos))))

def conversion(+n: Nat, +a: Word(n), +b: Word(n), +d: Word(n)) ->
  result(n, Nat.mul(Word.to_nat(n, a), Word.to_nat(n, b)), Word.to_nat(n, d), Q.convert(n, a, b, d)):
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

