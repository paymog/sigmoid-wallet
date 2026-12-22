import Base
import ./evm-budget.bend as B
import ../evm/intent.bend as I
import bend-mathlib@0.8.0.0/nat.bend as N

def selection(short: Bool, +floor: Nat, +estimate: Nat, result: Maybe<&2, Nat>) -> Type:
  match short result:
    case False{} None{}: Unit
    case False{} Some{_}: Empty
    case True{} None{}: N.lt(B.gas_cap(), Nat.max(floor, estimate))
    case True{} Some{+gas}:
      {gas == Nat.max(floor, estimate) : Nat} & N.le(floor, gas) & N.le(estimate, gas) & N.le(gas, B.gas_cap())

def bound(ok: Bool, +floor: Nat, +estimate: Nat, h: {Nat.is_le(Nat.max(floor, estimate), B.gas_cap()) == ok : Bool}) ->
  selection(True{}, floor, estimate, B.bounded(ok, Nat.max(floor, estimate))):
  match ok:
    case False{}: N.lt_of_not_le(Nat.max(floor, estimate), B.gas_cap(), h)
    case True{}: ({==}, N.le_max_left(floor, estimate), N.le_max_right(floor, estimate), h)

def choose(short: Bool, +floor: Nat, +xs: I.Octets) ->
  selection(short, floor, B.big(xs, 0n), B.choose(short, floor, xs)):
  match short:
    case False{}: Unit{}
    case True{}:
      +estimate = B.big(xs, 0n)
      bound(Nat.is_le(Nat.max(floor, estimate), B.gas_cap()), floor, estimate, {==})

law gas_limit:
  for +floor: Nat
  for +xs: I.Octets
  selection(Nat.is_le(List.length(&2, Nat, xs), 4n), floor, B.big(xs, 0n), B.gas_limit(floor, xs))

def gas_limit(floor, xs):
  choose(Nat.is_le(List.length(&2, Nat, xs), 4n), floor, xs)

def quotient(+x: Nat, +k: Nat, +b: Nat) -> {Nat.is_le(Nat.div(x, 1n+k), b) == Nat.is_le(x, Nat.add(k, Nat.mul(1n+k, b))) : Bool}:
  +q = Nat.div(x, 1n+k)
  %N.lt_succ_iff(q, b) : {_ == Nat.is_le(x, Nat.add(k, Nat.mul(1n+k, b))) : Bool}
  %N.not_is_le(1n+b, q) : {_ == Nat.is_le(x, Nat.add(k, Nat.mul(1n+k, b))) : Bool}
  %N.le_div_iff_mul_le_sym(1n+b, x, k) : {Bool.not(_) == Nat.is_le(x, Nat.add(k, Nat.mul(1n+k, b))) : Bool}
  %N.mul_comm(1n+k, 1n+b) : {Bool.not(Nat.is_le(_, x)) == Nat.is_le(x, Nat.add(k, Nat.mul(1n+k, b))) : Bool}
  %N.mul_succ_sym(1n+k, b) : {Bool.not(Nat.is_le(_, x)) == Nat.is_le(x, Nat.add(k, Nat.mul(1n+k, b))) : Bool}
  %N.add_comm(1n+k, Nat.mul(1n+k, b)) : {Bool.not(Nat.is_le(_, x)) == Nat.is_le(x, Nat.add(k, Nat.mul(1n+k, b))) : Bool}
  %N.lt_succ_iff(x, Nat.add(k, Nat.mul(1n+k, b))) : {Bool.not(Nat.is_le(1n+Nat.add(k, Nat.mul(1n+k, b)), x)) == _ : Bool}
  N.not_is_le(1n+Nat.add(k, Nat.mul(1n+k, b)), x)

def column(+k: Nat, +x: Nat, +a: Nat, +y: Nat, +b: Nat, h: N.le(y, k)) ->
  {Nat.is_le(Nat.add(Nat.div(Nat.add(Nat.sub(k, y), x), 1n+k), a), b) == Nat.is_le(Nat.add(x, Nat.mul(1n+k, a)), Nat.add(y, Nat.mul(1n+k, b))) : Bool}:
  +pad = Nat.sub(k, y)
  +u = Nat.mul(1n+k, a)
  +v = Nat.mul(1n+k, b)
  %N.add_mul_div_left(Nat.add(pad, x), a, k) : {Nat.is_le(_, b) == Nat.is_le(Nat.add(x, u), Nat.add(y, v)) : Bool}
  %N.add_assoc_sym(pad, x, u) : {Nat.is_le(Nat.div(_, 1n+k), b) == Nat.is_le(Nat.add(x, u), Nat.add(y, v)) : Bool}
  %N.add_le_add_iff_left_sym(pad, Nat.add(x, u), Nat.add(y, v)) : {Nat.is_le(Nat.div(Nat.add(pad, Nat.add(x, u)), 1n+k), b) == _ : Bool}
  %N.add_assoc(pad, y, v) : {Nat.is_le(Nat.div(Nat.add(pad, Nat.add(x, u)), 1n+k), b) == Nat.is_le(Nat.add(pad, Nat.add(x, u)), _) : Bool}
  %Equal.sym(Nat, Nat.add(pad, y), k, N.sub_add_cancel(k, y, h)) : {Nat.is_le(Nat.div(Nat.add(pad, Nat.add(x, u)), 1n+k), b) == Nat.is_le(Nat.add(pad, Nat.add(x, u)), Nat.add(_, v)) : Bool}
  quotient(Nat.add(pad, Nat.add(x, u)), k, b)

def number(n: Nat, +xs: I.Octets) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      Nat.add(B.digit(xs), Nat.mul(256n, number(k, B.rest(xs))))

def bytes(n: Nat, +xs: I.Octets) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+k:
      +Sigma<{Nat.is_le(B.digit(xs), 255n) == True{} : Bool}, _ => bytes(k, B.rest(xs))>

def debit(g: Nat, p: Nat, v: Nat) -> Nat:
  Nat.add(Nat.mul(g, p), v)

def expand(+r: Nat, +g: Nat, +p: Nat, +v: Nat, +a: Nat, +b: Nat) ->
  {debit(g, Nat.add(p, Nat.mul(r, a)), Nat.add(v, Nat.mul(r, b))) == Nat.add(debit(g, p, v), Nat.mul(r, debit(g, a, b))) : Nat}:
  %N.mul_add_sym(g, p, Nat.mul(r, a)) : {Nat.add(_, Nat.add(v, Nat.mul(r, b))) == Nat.add(debit(g, p, v), Nat.mul(r, debit(g, a, b))) : Nat}
  %N.mul_left_comm(r, g, a) : {Nat.add(Nat.add(Nat.mul(g, p), _), Nat.add(v, Nat.mul(r, b))) == Nat.add(debit(g, p, v), Nat.mul(r, debit(g, a, b))) : Nat}
  %N.mul_add_sym(r, Nat.mul(g, a), b) : {Nat.add(Nat.add(Nat.mul(g, p), Nat.mul(r, Nat.mul(g, a))), Nat.add(v, Nat.mul(r, b))) == Nat.add(debit(g, p, v), _) : Nat}
  N.add_add_add_comm(Nat.mul(g, p), Nat.mul(r, Nat.mul(g, a)), v, Nat.mul(r, b))

def carry(+n: Nat, +g: Nat, +p: I.Octets, +v: I.Octets, +f: I.Octets, +c: Nat, h: bytes(n, f)) ->
  {B.fits(n, g, p, v, f, c) == Nat.is_le(Nat.add(c, debit(g, number(n, p), number(n, v))), number(n, f)) : Bool}:
  match n:
    case 0n:
      %N.mul_zero_sym(g) : {Nat.is_le(c, 0n) == Nat.is_le(Nat.add(c, Nat.add(_, 0n)), 0n) : Bool}
      %N.add_zero_sym(c) : {Nat.is_le(c, 0n) == Nat.is_le(_, 0n) : Bool}
      {==}
    case 1n+k:
      (bounded, tail) = h
      +a = number(k, B.rest(p))
      +b = number(k, B.rest(v))
      +z = number(k, B.rest(f))
      +d = debit(g, B.digit(p), B.digit(v))
      +u = debit(g, a, b)
      +x = Nat.add(c, d)
      +y = B.digit(f)
      +q = Nat.div(Nat.add(Nat.sub(255n, y), x), 256n)
      %Equal.sym(Bool, B.fits(k, g, B.rest(p), B.rest(v), B.rest(f), q), Nat.is_le(Nat.add(q, u), z), carry(k, g, B.rest(p), B.rest(v), B.rest(f), q, tail)) : {_ == Nat.is_le(Nat.add(c, debit(g, number(1n+k, p), number(1n+k, v))), number(1n+k, f)) : Bool}
      %Equal.sym(Nat, debit(g, number(1n+k, p), number(1n+k, v)), Nat.add(d, Nat.mul(256n, u)), expand(256n, g, B.digit(p), B.digit(v), a, b)) : {Nat.is_le(Nat.add(q, u), z) == Nat.is_le(Nat.add(c, _), number(1n+k, f)) : Bool}
      %N.add_assoc(c, d, Nat.mul(256n, u)) : {Nat.is_le(Nat.add(q, u), z) == Nat.is_le(_, number(1n+k, f)) : Bool}
      column(255n, x, u, y, z, bounded)

def wei(xs: I.Octets) -> Nat:
  number(32n, List.reverse(&2, Nat, xs))

law exact_debit:
  for +gas: Nat
  for +price: I.Octets
  for +value: I.Octets
  for +funds: I.Octets
  for valid: bytes(32n, List.reverse(&2, Nat, funds))
  {B.covers(gas, price, value, funds) == Nat.is_le(Nat.add(Nat.mul(gas, wei(price)), wei(value)), wei(funds)) : Bool}

def exact_debit(gas, price, value, funds, valid):
  carry(32n, gas, List.reverse(&2, Nat, price), List.reverse(&2, Nat, value), List.reverse(&2, Nat, funds), 0n, valid)

def valid(xs: I.Octets) -> Data:
  bytes(32n, List.reverse(&2, Nat, xs))

def both(+a: Bool, +b: Bool, +x: Bool, +y: Bool, p: {a == x : Bool}, q: {b == y : Bool}) ->
  {Bool.and(a, b) == Bool.and(x, y) : Bool}:
  %p : {Bool.and(a, b) == Bool.and(_, y) : Bool}
  %q : {Bool.and(a, b) == Bool.and(a, _) : Bool}
  {==}

def gas_bound(+g: Nat, +p: I.Octets, +f: I.Octets, h: valid(f)) ->
  {B.covers(g, p, [], f) == Nat.is_le(debit(g, wei(p), wei([])), wei(f)) : Bool}:
  exact_debit(g, p, [], f, h)

def admission(+g: Nat, +p: I.Octets, +v: I.Octets, +limit: I.Octets, h: valid(limit)) ->
  {B.permitted(g, p, v, limit) == (Nat.is_lt(0n, List.length(&2, Nat, v)) && Nat.is_le(debit(g, wei(p), wei([])), wei(limit))) : Bool}:
  +nz = Nat.is_lt(0n, List.length(&2, Nat, v))
  both(nz, B.covers(g, p, [], limit), nz, Nat.is_le(debit(g, wei(p), wei([])), wei(limit)), {==}, gas_bound(g, p, limit, h))

law payment_budgets:
  for +g: Nat
  for +p: I.Octets
  for +v: I.Octets
  for +limit: I.Octets
  for +funds: I.Octets
  for +tokens: I.Octets
  for hl: valid(limit)
  for +hf: valid(funds)
  for ht: valid(tokens)
  {(B.permitted(g, p, v, limit) && B.covers(g, p, v, funds)) ==
   (Nat.is_lt(0n, List.length(&2, Nat, v)) && Nat.is_le(debit(g, wei(p), wei([])), wei(limit)) && Nat.is_le(Nat.add(Nat.mul(g, wei(p)), wei(v)), wei(funds))) : Bool} &
  {(B.permitted(g, p, v, limit) && B.covers(g, p, [], funds) && B.covers(0n, [], v, tokens)) ==
   (Nat.is_lt(0n, List.length(&2, Nat, v)) && Nat.is_le(debit(g, wei(p), wei([])), wei(limit)) && Nat.is_le(debit(g, wei(p), wei([])), wei(funds)) && Nat.is_le(wei(v), wei(tokens))) : Bool}

def payment_budgets(g, p, v, limit, funds, tokens, hl, hf, ht):
  +ok = B.permitted(g, p, v, limit)
  +cost = Nat.mul(g, wei(p))
  +maximum = debit(g, wei(p), wei([]))
  +allowed = Nat.is_lt(0n, List.length(&2, Nat, v)) && Nat.is_le(maximum, wei(limit))
  +gate = admission(g, p, v, limit, hl)
  native = both(ok, B.covers(g, p, v, funds), allowed, Nat.is_le(Nat.add(cost, wei(v)), wei(funds)), gate, exact_debit(g, p, v, funds, hf))
  gas = both(ok, B.covers(g, p, [], funds), allowed, Nat.is_le(maximum, wei(funds)), gate, gas_bound(g, p, funds, hf))
  (native, both(ok && B.covers(g, p, [], funds), B.covers(0n, [], v, tokens), allowed && Nat.is_le(maximum, wei(funds)), Nat.is_le(wei(v), wei(tokens)), gas, exact_debit(0n, [], v, tokens, ht)))
