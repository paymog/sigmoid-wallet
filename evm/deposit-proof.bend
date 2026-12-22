import Base
import ./deposit.bend as D
import ../amount-math.bend as M
import bend-mathlib@0.8.0.0/nat.bend as N

def step(+a: Nat, +b: Nat, +d: Nat, +base: Nat) ->
  {Nat.mod(Nat.add(Nat.mul(base, Nat.mod(a, d)), b), d) == Nat.mod(Nat.add(Nat.mul(base, a), b), d) : Nat}:
  +q = Nat.div(a, d)
  +r = Nat.mod(a, d)
  +x = Nat.mul(base, r)
  +y = Nat.mul(base, Nat.mul(d, q))
  %N.div_add_mod(a, d) : {Nat.mod(Nat.add(x, b), d) == Nat.mod(Nat.add(Nat.mul(base, _), b), d) : Nat}
  %N.add_comm(r, Nat.mul(d, q)) : {Nat.mod(Nat.add(x, b), d) == Nat.mod(Nat.add(Nat.mul(base, _), b), d) : Nat}
  %Equal.sym(Nat, Nat.mul(base, Nat.add(r, Nat.mul(d, q))), Nat.add(x, y), N.mul_add(base, r, Nat.mul(d, q))) :
    {Nat.mod(Nat.add(x, b), d) == Nat.mod(Nat.add(_, b), d) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(x, y), b), Nat.add(x, Nat.add(y, b)), N.add_assoc(x, y, b)) :
    {Nat.mod(Nat.add(x, b), d) == Nat.mod(_, d) : Nat}
  %N.add_comm(b, y) : {Nat.mod(Nat.add(x, b), d) == Nat.mod(Nat.add(x, _), d) : Nat}
  %N.add_assoc(x, b, y) : {Nat.mod(Nat.add(x, b), d) == Nat.mod(_, d) : Nat}
  %N.mul_comm(q, d) : {Nat.mod(Nat.add(x, b), d) == Nat.mod(Nat.add(Nat.add(x, b), Nat.mul(base, _)), d) : Nat}
  %N.mul_assoc(base, q, d) : {Nat.mod(Nat.add(x, b), d) == Nat.mod(Nat.add(Nat.add(x, b), _), d) : Nat}
  N.add_mul_mod_self_right_sym(Nat.add(x, b), d, Nat.mul(base, q))

def positive(+a: Nat, +b: Nat) ->
  {Nat.is_lt(0n, a) || Nat.is_lt(0n, b) == Nat.is_lt(0n, Nat.add(Nat.mul(256n, a), b)) : Bool}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def exact(+xs: M.Octets, +a: Nat, +d: Nat) ->
  {D.check(xs, Nat.is_lt(0n, a), Nat.mod(a, d), d) ==
    Nat.is_lt(0n, M.big(xs, 256n, a)) && Nat.is_eq(Nat.mod(M.big(xs, 256n, a), d), 0n) : Bool}:
  match xs:
    case Nil{}: {==}
    case Con{b, rest}:
      +next = Nat.add(Nat.mul(256n, a), b)
      +v = M.big(rest, 256n, next)
      %Equal.sym(Bool, Nat.is_lt(0n, a) || Nat.is_lt(0n, b), Nat.is_lt(0n, next), positive(a, b)) :
        {D.check(rest, _, Nat.mod(Nat.add(Nat.mul(256n, Nat.mod(a, d)), b), d), d) == Nat.is_lt(0n, v) && Nat.is_eq(Nat.mod(v, d), 0n) : Bool}
      %Equal.sym(Nat, Nat.mod(Nat.add(Nat.mul(256n, Nat.mod(a, d)), b), d), Nat.mod(next, d), step(a, b, d, 256n)) :
        {D.check(rest, Nat.is_lt(0n, next), _, d) == Nat.is_lt(0n, v) && Nat.is_eq(Nat.mod(v, d), 0n) : Bool}
      exact(rest, next, d)

def start(+xs: M.Octets, +d: Nat) ->
  {D.valid(xs, d) == Nat.is_lt(0n, M.big(xs, 256n, 0n)) && Nat.is_eq(Nat.mod(M.big(xs, 256n, 0n), d), 0n) : Bool}:
  match d:
    case 0n: exact(xs, 0n, 0n)
    case 1n+k: exact(xs, 0n, 1n+k)

law valid_exactly:
  for +xs: M.Octets
  {D.valid(xs, D.scale()) == Nat.is_lt(0n, M.big(xs, 256n, 0n)) && Nat.is_eq(Nat.mod(M.big(xs, 256n, 0n), D.scale()), 0n) : Bool}

def valid_exactly(xs):
  start(xs, D.scale())
