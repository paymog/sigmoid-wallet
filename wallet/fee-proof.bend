import Base
import ./fee.bend as Fee
import bend-mathlib@0.8.0.0/nat.bend as N

def cancel(+a: Nat, +b: Nat, +k: Nat, h: N.le(Nat.add(a, k), Nat.add(b, k))) -> N.le(a, b):
  Equal.trans(Bool, Nat.is_le(a, b), Nat.is_le(Nat.add(a, k), Nat.add(b, k)), True{}, N.add_le_add_iff_right(a, b, k), h)

def bound(+n: Nat, +k: Nat, +q: Nat, +r: Nat, e: {Nat.add(q, r) == Nat.add(n, k) : Nat}, h: N.lt(r, 1n+k)) -> N.le(n, q):
  cancel(n, q, k, Equal.trans(Bool, Nat.is_le(Nat.add(n, k), Nat.add(q, k)), Nat.is_le(Nat.add(q, r), Nat.add(q, k)), True{}, Equal.cong(Nat, Bool, x => Nat.is_le(x, Nat.add(q, k)), Nat.add(n, k), Nat.add(q, r), Equal.sym(Nat, Nat.add(q, r), Nat.add(n, k), e)), N.add_le_add_left(r, k, q, N.le_of_lt_succ(r, k, h))))

def covers(+n: Nat, +k: Nat) -> N.le(n, Nat.mul(1n+k, Fee.round(n, k))):
  +x = Nat.add(n, k)
  bound(n, k, Nat.mul(1n+k, Nat.div(x, 1n+k)), Nat.mod(x, 1n+k), N.div_add_mod(x, 1n+k), N.mod_lt(x, k))

law never_understate:
  for +rate: Nat
  N.le(rate, Nat.mul(1000n, Fee.sat_vb(rate)))

def never_understate(rate):
  covers(rate, 999n)
