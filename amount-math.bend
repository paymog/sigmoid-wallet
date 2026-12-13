import Base
import bend-mathlib@0.8.0.0/nat.bend as N

def Octets() -> Data:
  List<&2, Nat>

def bounded(xs: Octets, +base: Nat) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      N.lt(b, base) & bounded(rest, base)

def little(xs: Octets, +base: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{b, rest}:
      Nat.add(b, Nat.mul(base, little(rest, base)))

def big(xs: Octets, +base: Nat, acc: Nat) -> Nat:
  match xs:
    case Nil{}:
      acc
    case Con{b, rest}:
      big(rest, base, Nat.add(Nat.mul(base, acc), b))

def digit_mul(+base: Nat, +d: Nat, +carry: Nat, +rest: Nat) ->
  {Nat.add(Nat.mod(Nat.add(Nat.mul(d, base), carry), 10n), Nat.mul(10n, Nat.add(Nat.mul(base, rest), Nat.div(Nat.add(Nat.mul(d, base), carry), 10n)))) ==
    Nat.add(Nat.mul(base, Nat.add(d, Nat.mul(10n, rest))), carry) : Nat}:
  +x = Nat.add(Nat.mul(d, base), carry)
  +r = Nat.mod(x, 10n)
  +q = Nat.div(x, 10n)
  +p = Nat.mul(base, rest)
  %Equal.sym(Nat, Nat.mul(10n, Nat.add(p, q)), Nat.add(Nat.mul(10n, p), Nat.mul(10n, q)), N.mul_add(10n, p, q)) :
    {Nat.add(r, _) == Nat.add(Nat.mul(base, Nat.add(d, Nat.mul(10n, rest))), carry) : Nat}
  %N.add_comm(Nat.mul(10n, q), Nat.mul(10n, p)) :
    {Nat.add(r, _) == Nat.add(Nat.mul(base, Nat.add(d, Nat.mul(10n, rest))), carry) : Nat}
  %N.add_assoc(r, Nat.mul(10n, q), Nat.mul(10n, p)) :
    {_ == Nat.add(Nat.mul(base, Nat.add(d, Nat.mul(10n, rest))), carry) : Nat}
  %N.add_comm(Nat.mul(10n, q), r) :
    {Nat.add(_, Nat.mul(10n, p)) == Nat.add(Nat.mul(base, Nat.add(d, Nat.mul(10n, rest))), carry) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.mul(10n, q), r), x, N.div_add_mod(x, 10n)) : {Nat.add(_, Nat.mul(10n, p)) == Nat.add(Nat.mul(base, Nat.add(d, Nat.mul(10n, rest))), carry) : Nat}
  %Equal.sym(Nat, Nat.mul(base, Nat.add(d, Nat.mul(10n, rest))), Nat.add(Nat.mul(base, d), Nat.mul(base, Nat.mul(10n, rest))), N.mul_add(base, d, Nat.mul(10n, rest))) :
    {Nat.add(x, Nat.mul(10n, p)) == Nat.add(_, carry) : Nat}
  %N.mul_assoc(base, 10n, rest) : {Nat.add(x, Nat.mul(10n, p)) == Nat.add(Nat.add(Nat.mul(base, d), _), carry) : Nat}
  %N.mul_comm(10n, base) : {Nat.add(x, Nat.mul(10n, p)) == Nat.add(Nat.add(Nat.mul(base, d), Nat.mul(_, rest)), carry) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.mul(10n, base), rest), Nat.mul(10n, p), N.mul_assoc(10n, base, rest)) :
    {Nat.add(x, Nat.mul(10n, p)) == Nat.add(Nat.add(Nat.mul(base, d), _), carry) : Nat}
  %N.mul_comm(base, d) : {Nat.add(Nat.add(_, carry), Nat.mul(10n, p)) == Nat.add(Nat.add(Nat.mul(base, d), Nat.mul(10n, p)), carry) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(base, d), carry), Nat.mul(10n, p)), Nat.add(Nat.mul(base, d), Nat.add(carry, Nat.mul(10n, p))), N.add_assoc(Nat.mul(base, d), carry, Nat.mul(10n, p))) :
    {_ == Nat.add(Nat.add(Nat.mul(base, d), Nat.mul(10n, p)), carry) : Nat}
  %N.add_comm(Nat.mul(10n, p), carry) :
    {Nat.add(Nat.mul(base, d), _) == Nat.add(Nat.add(Nat.mul(base, d), Nat.mul(10n, p)), carry) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(base, d), Nat.mul(10n, p)), carry), Nat.add(Nat.mul(base, d), Nat.add(Nat.mul(10n, p), carry)), N.add_assoc(Nat.mul(base, d), Nat.mul(10n, p), carry))

def div_below.case(ok: Bool, +x: Nat, +m: Nat, +d: Nat,
    e: {Nat.is_lt(Nat.div(x, d), m) == ok : Bool}, h: N.lt(x, Nat.mul(d, m))) ->
  N.lt(Nat.div(x, d), m):
  match ok:
    case True{}:
      e
    case False{}:
      +q = Nat.div(x, d)
      +r = Nat.mod(x, d)
      +p = Nat.mul(d, m)
      +dq = Nat.mul(d, q)
      +hm = N.mul_le_mul_left(m, q, d, N.le_of_not_lt(q, m, e))
      +hx : N.le(dq, x) = (
        %N.div_add_mod(x, d) : N.le(dq, _)
        N.le_add_right(dq, r)
      )
      Empty.absurd(N.lt(q, m), N.lt_irrefl(x)(N.lt_of_lt_of_le(x, p, x, h, N.le_trans(p, dq, x, hm, hx))))

def div_below(+x: Nat, +m: Nat, +d: Nat, h: N.lt(x, Nat.mul(d, m))) ->
  N.lt(Nat.div(x, d), m):
  div_below.case(Nat.is_lt(Nat.div(x, d), m), x, m, d, {==}, h)

def carry_below(+base: Nat, +d: Nat, +c: Nat, hd: N.lt(d, 10n), hc: N.lt(c, base)) ->
  N.lt(Nat.div(Nat.add(Nat.mul(d, base), c), 10n), base):
  +p = Nat.mul(d, base)
  +limit = Nat.mul(9n, base)
  div_below(Nat.add(p, c), base, 10n,
    N.lt_of_le_of_lt(Nat.add(p, c), Nat.add(limit, c), Nat.mul(10n, base),
      N.add_le_add_right(p, limit, c, N.mul_le_mul_right(d, 9n, base, N.le_of_lt_succ(d, 9n, hd))),
      (%N.add_comm(limit, base) : N.lt(Nat.add(limit, c), _);
        N.add_lt_add_left(c, base, limit, hc))))

def pow10(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+p:
      Nat.mul(10n, pow10(p))

def rem_value(+x: Nat) ->
  {Nat.add(Nat.mod(x, 10n), Nat.mul(10n, Nat.div(x, 10n))) == x : Nat}:
  %N.add_comm(Nat.mul(10n, Nat.div(x, 10n)), Nat.mod(x, 10n)) : {_ == x : Nat}
  N.div_add_mod(x, 10n)
