import Base
import ./evm-batch.bend as M
import ./evm-budget.bend as B
import ./evm-budget-proof.bend as P
import ../evm/intent.bend as I
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

type Numbered is Data:
  Numbered{row: M.Row, nonce: Nat}

def Manifest() -> Data: Maybe<&2, List<&2, Numbered>>

def project(xs: M.Items) -> List<&2, Numbered>:
  match xs:
    case Nil{}: []
    case M.Item{row, n} <> rest: Numbered{row, Int.U64.to_nat(n)} <> project(rest)

def numbers(xs: M.Plans) -> Manifest:
  match xs:
    case None{}: None{}
    case Some{items}: Some{project(items)}

def attach(free: Bool, row: M.Row, n: Nat, tail: Manifest) -> Manifest:
  match free tail:
    case True{} Some{items}: Some{Numbered{row, n} <> items}
    case _ _: None{}

def expected(xs: M.Rows, +n: Nat, +limit: Nat) -> Manifest:
  match xs:
    case Nil{}: Some{[]}
    case row <> rest: attach(Nat.is_lt(n, limit), row, n, expected(rest, 1n+n, limit))

def increment(+n: Nat, +x: Word(n), +one: Word(n), +y: Word(n), +unit: {Word.to_nat(n, one) == 1n : Nat}, less: N.lt(Word.to_nat(n, x), Word.to_nat(n, y))) ->
  {Word.to_nat(n, Word.add(n, one, x)) == 1n+Word.to_nat(n, x) : Nat}:
  +a = Word.to_nat(n, x)
  +b = Word.to_nat(n, y)
  fit = N.lt_of_le_of_lt(1n+a, b, L.pow2(n), N.succ_le_of_lt(a, b, less), L.word_to_nat_lt(n, y))
  %unit : {Word.to_nat(n, Word.add(n, one, x)) == Nat.add(_, a) : Nat}
  L.word_add_nat(n, one, x, (%Equal.sym(Nat, Word.to_nat(n, one), 1n, unit) : N.lt(Nat.add(_, a), L.pow2(n)); fit))

def successor(+a: Int.U64, +b: Int.U64, +one: Int.U64, unit: {Int.U64.to_nat(one) == 1n : Nat}, h: N.lt(Int.U64.to_nat(a), Int.U64.to_nat(b))) ->
  {Int.U64.to_nat(Int.U64.add(one, a)) == 1n+Int.U64.to_nat(a) : Nat}:
  match a b one:
    case Int.U64{x} Int.U64{y} Int.U64{w}: increment(64n, x, w, y, unit, h)

def comparison(+a: Int.U64, +b: Int.U64) -> {Int.U64.is_lt(a, b) == Nat.is_lt(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Bool}:
  match a b:
    case Int.U64{x} Int.U64{y}: Equal.cong(Cmp, Bool, Cmp.is_lt, Word.cmp(64n, x, y), Nat.cmp(Word.to_nat(64n, x), Word.to_nat(64n, y)), L.word_cmp_nat(64n, x, y))

def cons(+row: M.Row, +n: Int.U64, +tail: M.Plans) ->
  {numbers(M.prepend(True{}, M.Item{row, n}, tail)) == attach(True{}, row, Int.U64.to_nat(n), numbers(tail)) : Manifest}:
  match tail:
    case None{}: {==}
    case Some{_}: {==}

def step(+ok: Bool, +row: M.Row, +xs: M.Rows, +n: Int.U64, +stop: Int.U64, +tail: M.Plans,
    h: {Nat.is_lt(Int.U64.to_nat(n), Int.U64.to_nat(stop)) == ok : Bool},
    ih: {numbers(tail) == expected(xs, Int.U64.to_nat(M.next(n)), Int.U64.to_nat(stop)) : Manifest}) ->
  {numbers(M.prepend(ok, M.Item{row, n}, tail)) == attach(ok, row, Int.U64.to_nat(n), expected(xs, 1n+Int.U64.to_nat(n), Int.U64.to_nat(stop))) : Manifest}:
  match ok:
    case False{}: {==}
    case True{}:
      %successor(n, stop, Int.U64.from_u32(1), {==}, h) : {numbers(M.prepend(True{}, M.Item{row, n}, tail)) == attach(True{}, row, Int.U64.to_nat(n), expected(xs, _, Int.U64.to_nat(stop))) : Manifest}
      %ih : {numbers(M.prepend(True{}, M.Item{row, n}, tail)) == attach(True{}, row, Int.U64.to_nat(n), _) : Manifest}
      cons(row, n, tail)

# Two rows starting at 2^64-2, or a reservation in the middle, must refuse the whole list.
law consecutive:
  for +rows: M.Rows
  for +first: Int.U64
  for +stop: Int.U64
  {numbers(M.assign(rows, first, stop)) == expected(rows, Int.U64.to_nat(first), Int.U64.to_nat(stop)) : Manifest}

def consecutive(rows, first, stop):
  match rows:
    case Nil{}: {==}
    case +row <> +xs:
      +a = Int.U64.to_nat(first)
      +b = Int.U64.to_nat(stop)
      +tail = M.assign(xs, M.next(first), stop)
      %comparison(first, stop) : {numbers(M.prepend(Int.U64.is_lt(first, stop), M.Item{row, first}, tail)) == attach(_, row, a, expected(xs, 1n+a, b)) : Manifest}
      step(Int.U64.is_lt(first, stop), row, xs, first, stop, tail, Equal.sym(Bool, Int.U64.is_lt(first, stop), Nat.is_lt(a, b), comparison(first, stop)), consecutive(xs, M.next(first), stop))

def values(xs: M.Charges, +n: Nat) -> Nat:
  match xs:
    case Nil{}: 0n
    case M.Charge{v, _} <> rest: Nat.add(P.number(n, List.reverse(&2, Nat, v)), values(rest, n))

def fees(xs: M.Charges, +price: Nat) -> Nat:
  match xs:
    case Nil{}: 0n
    case M.Charge{_, gas} <> rest: Nat.add(Nat.mul(gas, price), fees(rest, price))

def distribute(+xs: M.Charges, +price: Nat) -> {Nat.mul(M.gas(xs), price) == fees(xs, price) : Nat}:
  match xs:
    case Nil{}: {==}
    case M.Charge{_, +g} <> +rest:
      %distribute(rest, price) : {Nat.mul(Nat.add(g, M.gas(rest)), price) == Nat.add(Nat.mul(g, price), _) : Nat}
      N.add_mul(g, M.gas(rest), price)

def drop(+xs: I.Octets) -> {List.drop(&2, Nat, xs, 0n) == xs : I.Octets}:
  match xs:
    case Nil{}: {==}
    case _ <> _: {==}

def sum(+n: Nat, +a: I.Octets, +b: I.Octets) ->
  {P.number(n, M.plus(n, a, b)) == Nat.add(P.number(n, a), P.number(n, b)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      +x = B.digit(a)
      +y = B.digit(b)
      +u = P.number(k, B.rest(a))
      +v = P.number(k, B.rest(b))
      +tail = M.plus(k, B.rest(a), B.rest(b))
      %Equal.sym(I.Octets, List.drop(&2, Nat, tail, 0n), tail, drop(tail)) :
        {Nat.add(Nat.add(x, y), Nat.mul(256n, P.number(k, _))) == Nat.add(P.number(1n+k, a), P.number(1n+k, b)) : Nat}
      %Equal.sym(Nat, P.number(k, M.plus(k, B.rest(a), B.rest(b))), Nat.add(u, v), sum(k, B.rest(a), B.rest(b))) :
        {Nat.add(Nat.add(x, y), Nat.mul(256n, _)) == Nat.add(P.number(1n+k, a), P.number(1n+k, b)) : Nat}
      %N.mul_add_sym(256n, u, v) : {Nat.add(Nat.add(x, y), _) == Nat.add(P.number(1n+k, a), P.number(1n+k, b)) : Nat}
      N.add_add_add_comm(x, y, Nat.mul(256n, u), Nat.mul(256n, v))

def zero(+n: Nat) -> {P.number(n, []) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Nat, P.number(k, []), 0n, zero(k)) : {Nat.mul(256n, _) == 0n : Nat}
      N.mul_zero(256n)

def total(+xs: M.Charges, +n: Nat) -> {P.number(n, M.columns(xs, n)) == values(xs, n) : Nat}:
  match xs:
    case Nil{}: zero(n)
    case M.Charge{+v, _} <> +rest:
      +a = List.reverse(&2, Nat, v)
      %total(rest, n) : {P.number(n, M.plus(n, a, M.columns(rest, n))) == Nat.add(P.number(n, a), _) : Nat}
      sum(n, a, M.columns(rest, n))

def bounds(+cost: Nat, +v: Nat, +z: Nat, +f: Nat, +c: Nat, +fee: Nat, +amount: Nat, +paid: Bool, +allowed: Bool,
    +d: {cost == fee : Nat}, t: {v == amount : Nat}, e: {z == 0n : Nat},
    a: {paid == Nat.is_le(Nat.add(cost, v), f) : Bool}, b: {allowed == Nat.is_le(Nat.add(cost, z), c) : Bool}) ->
    {(paid && allowed) == (Nat.is_le(Nat.add(fee, amount), f) && Nat.is_le(fee, c)) : Bool}:
  %d : {(paid && allowed) == (Nat.is_le(Nat.add(_, amount), f) && Nat.is_le(fee, c)) : Bool}
  %d : {(paid && allowed) == (Nat.is_le(Nat.add(cost, amount), f) && Nat.is_le(_, c)) : Bool}
  %t : {(paid && allowed) == (Nat.is_le(Nat.add(cost, _), f) && Nat.is_le(cost, c)) : Bool}
  %N.add_zero(cost) : {(paid && allowed) == (Nat.is_le(Nat.add(cost, v), f) && Nat.is_le(_, c)) : Bool}
  %e : {(paid && allowed) == (Nat.is_le(Nat.add(cost, v), f) && Nat.is_le(Nat.add(cost, _), c)) : Bool}
  P.both(paid, allowed, Nat.is_le(Nat.add(cost, v), f), Nat.is_le(Nat.add(cost, z), c), a, b)

# Two values of 2^255 cannot fit, even with zero fees and a balance of 2^256-1.
law aggregate:
  for +items: M.Charges
  for +price: I.Octets
  for +balance: I.Octets
  for +cap: I.Octets
  for +n: Nat
  for funds: P.bytes(n, List.reverse(&2, Nat, balance))
  for limit: P.bytes(n, List.reverse(&2, Nat, cap))
  {M.affordable(items, price, balance, cap, n) ==
    (Nat.is_le(Nat.add(fees(items, P.number(n, List.reverse(&2, Nat, price))), values(items, n)), P.number(n, List.reverse(&2, Nat, balance))) &&
     Nat.is_le(fees(items, P.number(n, List.reverse(&2, Nat, price))), P.number(n, List.reverse(&2, Nat, cap)))) : Bool}

def aggregate(items, price, balance, cap, n, funds, limit):
  +g = M.gas(items)
  +p = List.reverse(&2, Nat, price)
  +v = M.columns(items, n)
  +b = List.reverse(&2, Nat, balance)
  +c = List.reverse(&2, Nat, cap)
  bounds(Nat.mul(g, P.number(n, p)), P.number(n, v), P.number(n, []), P.number(n, b), P.number(n, c), fees(items, P.number(n, p)), values(items, n),
    B.fits(n, g, p, v, b, 0n), B.fits(n, g, p, [], c, 0n), distribute(items, P.number(n, p)), total(items, n), zero(n),
    P.carry(n, g, p, v, b, 0n, funds), P.carry(n, g, p, [], c, 0n, limit))
