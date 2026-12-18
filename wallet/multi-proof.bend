import Base
import ./multi.bend as M
import ./preflight-proof.bend as PF
import ../bitcoin/psbt.bend as P
import bend-mathlib@0.8.0.0/bool.bend as B

def no(-T: Type, h: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, B.false_ne_true()(h))

def both(a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      no({Bool.and(False{}, b) == True{} : Bool}, ha)

# x differs from every key in ys.
def apart(x: M.Octets, ys: List<&2, M.Octets>) -> Type:
  match ys:
    case Nil{}:
      Unit
    case Con{y, rest}:
      ({x == y : List<&2, Nat>} -> Empty) & apart(x, rest)

# No two keys of the list are equal.
def nodup(keys: List<&2, M.Octets>) -> Type:
  match keys:
    case Nil{}:
      Unit
    case Con{x, rest}:
      apart(x, rest) & nodup(rest)

def bounded(k: Nat, n: Nat) -> Type:
  {Nat.is_le(1n, k) == True{} : Bool} & {Nat.is_le(k, n) == True{} : Bool} & {Nat.is_le(2n, n) == True{} : Bool} & {Nat.is_le(n, 15n) == True{} : Bool}

def clear(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      no({True{} == False{} : Bool}, h)

def decide(+b: Bool, h: {b == True{} : Bool} -> Empty) -> {Bool.not(b) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, h({==}))

def same_of_eq(+x: M.Octets, +y: M.Octets, e: {x == y : List<&2, Nat>}) -> {P.same(x, y) == True{} : Bool}:
  %e : {P.same(x, _) == True{} : Bool}
  PF.refl(x)

def clash(+x: M.Octets, +y: M.Octets, h: {Bool.not(P.same(x, y)) == True{} : Bool}, e: {x == y : List<&2, Nat>}) -> Empty:
  B.false_ne_true()(Equal.trans(Bool, False{}, P.same(x, y), True{}, Equal.sym(Bool, P.same(x, y), False{}, clear(P.same(x, y), h)), same_of_eq(x, y, e)))

def absent_apart(+x: M.Octets, +ys: List<&2, M.Octets>, +h: {M.absent(x, ys) == True{} : Bool}) -> apart(x, ys):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      +ne = Bool.not(P.same(x, y))
      (e => clash(x, y, B.eq_true_of_and_left(ne, M.absent(x, rest), h), e), absent_apart(x, rest, B.eq_true_of_and_right(ne, M.absent(x, rest), h)))

def distinct_nodup(+keys: List<&2, M.Octets>, +h: {M.distinct(keys) == True{} : Bool}) -> nodup(keys):
  match keys:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (absent_apart(x, rest, B.eq_true_of_and_left(M.absent(x, rest), M.distinct(rest), h)), distinct_nodup(rest, B.eq_true_of_and_right(M.absent(x, rest), M.distinct(rest), h)))

def apart_absent(+x: M.Octets, +ys: List<&2, M.Octets>, h: apart(x, ys)) -> {M.absent(x, ys) == True{} : Bool}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      (ne, tail) = h
      both(Bool.not(P.same(x, y)), M.absent(x, rest), decide(P.same(x, y), s => ne(PF.equal(x, y, s))), apart_absent(x, rest, tail))

def nodup_distinct(+keys: List<&2, M.Octets>, h: nodup(keys)) -> {M.distinct(keys) == True{} : Bool}:
  match keys:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      (head, tail) = h
      both(M.absent(x, rest), M.distinct(rest), apart_absent(x, rest, head), nodup_distinct(rest, tail))

# An accepted multisig account has a threshold from 1 to the key count, 2 to 15 keys, and no repeated key.
law threshold_and_keys:
  for +k: Nat
  for +keys: List<&2, M.Octets>
  for +ok: {M.policy(k, keys) == True{} : Bool}
  bounded(k, List.length(&2, M.Octets, keys)) & nodup(keys)

def threshold_and_keys(k, keys, ok):
  +n = List.length(&2, M.Octets, keys)
  +t = B.eq_true_of_and_left(M.threshold(k, n), M.distinct(keys), ok)
  +a = Nat.is_le(1n, k)
  +b = Nat.is_le(k, n)
  +c = Nat.is_le(2n, n)
  +d = Nat.is_le(n, 15n)
  +t2 = B.eq_true_of_and_right(a, Bool.and(b, Bool.and(c, d)), t)
  +t3 = B.eq_true_of_and_right(b, Bool.and(c, d), t2)
  ((B.eq_true_of_and_left(a, Bool.and(b, Bool.and(c, d)), t), (B.eq_true_of_and_left(b, Bool.and(c, d), t2), (B.eq_true_of_and_left(c, d, t3), B.eq_true_of_and_right(c, d, t3)))), distinct_nodup(keys, B.eq_true_of_and_right(M.threshold(k, n), M.distinct(keys), ok)))

# Every such account is accepted, so the policy refuses only what the law above excludes.
law accepts_valid_account:
  for +k: Nat
  for +keys: List<&2, M.Octets>
  for h: bounded(k, List.length(&2, M.Octets, keys)) & nodup(keys)
  {M.policy(k, keys) == True{} : Bool}

def accepts_valid_account(k, keys, h):
  ((a, (b, (c, d))), unique) = h
  +n = List.length(&2, M.Octets, keys)
  both(M.threshold(k, n), M.distinct(keys), both(Nat.is_le(1n, k), Bool.and(Nat.is_le(k, n), Bool.and(Nat.is_le(2n, n), Nat.is_le(n, 15n))), a, both(Nat.is_le(k, n), Bool.and(Nat.is_le(2n, n), Nat.is_le(n, 15n)), b, both(Nat.is_le(2n, n), Nat.is_le(n, 15n), c, d))), nodup_distinct(keys, unique))
