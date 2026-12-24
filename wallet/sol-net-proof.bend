import Base
import ./sol-net.bend as Net
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def value(x: Int.U64) -> Nat:
  Int.U64{w} = x
  Word.to_nat(64n, w)

def ordered(+a: Int.U64, +b: Int.U64, ok: {Int.U64.is_le(a, b) == True{} : Bool}) -> N.le(value(a), value(b)):
  match a b:
    case Int.U64{x} Int.U64{y}:
      %L.word_cmp_nat(64n, x, y) : {Cmp.is_le(_) == True{} : Bool}
      ok

def equal(+a: Int.U64, +b: Int.U64, ok: {Int.U64.is_eq(a, b) == True{} : Bool}) -> {value(a) == value(b) : Nat}:
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      N.eq_of_is_eq(Word.to_nat(64n, x), Word.to_nat(64n, y),
        (%L.word_cmp_nat(64n, x, y) : {Cmp.is_eq(_) == True{} : Bool}; ok))

def difference(+a: Int.U64, +b: Int.U64, +le: N.le(value(a), value(b))) ->
    {value(b) == Nat.add(value(a), value(Int.U64.sub(b, a))) : Nat}:
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      +lo = Word.to_nat(64n, x)
      +hi = Word.to_nat(64n, y)
      %Equal.sym(Nat, Word.to_nat(64n, Word.sub(64n, y, x)), Nat.sub(hi, lo), L.word_sub_nat(64n, y, x, le)) : {hi == Nat.add(lo, _) : Nat}
      Equal.sym(Nat, Nat.add(lo, Nat.sub(hi, lo)), hi, N.add_sub_of_le(lo, hi, le))

def received(a: Int.U64, +b: Int.U64, units: Int.U64, result: Maybe<&2, Int.U64>) -> Type:
  match result:
    case None{}: Unit
    case Some{y}: {y == b : Int.U64} & {value(b) == Nat.add(value(a), value(units)) : Nat}

def check_transfer(le: Bool, eq: Bool, +a: Int.U64, +b: Int.U64, +units: Int.U64,
    h: {Int.U64.is_le(a, b) == le : Bool}, e: {Int.U64.is_eq(Int.U64.sub(b, a), units) == eq : Bool}) ->
    received(a, b, units, Bool.pick(Maybe<&2, Int.U64>, le && eq, Some{b}, None{})):
  match le eq:
    case False{} _: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}:
      ({==}, (%equal(Int.U64.sub(b, a), units, e) : {value(b) == Nat.add(value(a), _) : Nat}; difference(a, b, ordered(a, b, h))))

law recipient:
  for +a: Int.U64
  for +b: Int.U64
  for +units: Int.U64
  received(a, b, units, Net.transfer(Some{a}, Some{b}, units))

def recipient(a, b, units):
  check_transfer(Int.U64.is_le(a, b), Int.U64.is_eq(Int.U64.sub(b, a), units), a, b, units, {==}, {==})

# A carry would put the sum below the first operand, since the second is less than the modulus.
def no_wrap(carry: Bool, +x: Nat, +y: Nat, +sum: Nat, +m: Nat, le: N.le(x, sum), lt: N.lt(y, m),
    e: {Nat.add(sum, L.scale(carry, m)) == Nat.add(x, y) : Nat}) -> {sum == Nat.add(x, y) : Nat}:
  match carry:
    case False{}: Equal.trans(Nat, sum, Nat.add(sum, 0n), Nat.add(x, y), N.add_zero_sym(sum), e)
    case True{}:
      +s = Nat.add(x, y)
      Empty.absurd({sum == s : Nat}, N.lt_irrefl(s)(
        (%e : N.lt(s, _); N.lt_of_lt_of_le(s, Nat.add(x, m), Nat.add(sum, m), N.add_lt_add_left(y, m, x, lt), N.add_le_add_right(x, sum, m, le)))))

def word_sum(+n: Nat, +x: Word(n), +y: Word(n), le: N.le(Word.to_nat(n, x), Word.to_nat(n, Word.add(n, x, y)))) ->
    {Word.to_nat(n, Word.add(n, x, y)) == Nat.add(Word.to_nat(n, x), Word.to_nat(n, y)) : Nat}:
  no_wrap(L.carry(n, x, y, False{}), Word.to_nat(n, x), Word.to_nat(n, y), Word.to_nat(n, Word.add(n, x, y)),
    L.pow2(n), le, L.word_to_nat_lt(n, y), L.word_adc_nat(n, x, y, False{}))

def addition(+a: Int.U64, +b: Int.U64, le: N.le(value(a), value(Int.U64.add(a, b)))) ->
    {value(Int.U64.add(a, b)) == Nat.add(value(a), value(b)) : Nat}:
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      word_sum(64n, x, y, le)

def paid(before: Int.U64, after: Int.U64, +quote: Int.U64, max: Int.U64, expected: Int.U64, result: Maybe<&2, Int.U64>) -> Type:
  match result:
    case None{}: Unit
    case Some{+net}:
      {value(net) == Nat.add(value(after), value(quote)) : Nat} & N.le(value(quote), value(max)) & {value(before) == Nat.add(value(net), value(expected)) : Nat}

def checked(result: Maybe<&2, Int.U64>, +before: Int.U64, +after: Int.U64, +quote: Int.U64, +max: Int.U64, +expected: Int.U64, +net: Int.U64,
    sum: {value(net) == Nat.add(value(after), value(quote)) : Nat}, bound: N.le(value(quote), value(max)),
    ok: received(net, before, expected, result)) ->
    paid(before, after, quote, max, expected, Maybe.bind(&2, Int.U64, Int.U64, result, _ => Some{net})):
  match result:
    case None{}: Unit{}
    case Some{_}:
      (_, debit) = ok
      (sum, bound, debit)

def check_refund(cap: Bool, safe: Bool, +before: Int.U64, +after: Int.U64, +quote: Int.U64, +max: Int.U64, +expected: Int.U64,
    bound: {Int.U64.is_le(quote, max) == cap : Bool}, le: {Int.U64.is_le(after, Int.U64.add(after, quote)) == safe : Bool}) ->
    paid(before, after, quote, max, expected, Net.adjust(Some{before}, Bool.pick(Maybe<&2, Int.U64>, cap && safe, Some{Int.U64.add(after, quote)}, None{}), Some{expected})):
  match cap safe:
    case False{} _: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}:
      +net = Int.U64.add(after, quote)
      checked(Net.transfer(Some{net}, Some{before}, expected), before, after, quote, max, expected, net,
        addition(after, quote, ordered(after, net, le)), ordered(quote, max, bound), recipient(net, before, expected))

law payer:
  for +before: Int.U64
  for +after: Int.U64
  for +quote: Int.U64
  for +max: Int.U64
  for +expected: Int.U64
  paid(before, after, quote, max, expected, Net.adjust(Some{before}, Net.refund(Some{after}, Some{quote}, Some{max}), Some{expected}))

def payer(before, after, quote, max, expected):
  check_refund(Int.U64.is_le(quote, max), Int.U64.is_le(after, Int.U64.add(after, quote)), before, after, quote, max, expected, {==}, {==})
