import Base
import ./review-field.bend as F
import ./intent.bend as I
import ../wallet/evm-auth-proof.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import ../amount.bend as Amount
import ../amount-proof.bend as Decimal
import ../amount-math.bend as M
import ../decoding.bend as D
import ../wallet/change-number-proof.bend as W

def yes(b: Bool) -> Data:
  {b == True{} : Bool}

def both(+a: Bool, +b: Bool, x: yes(a), y: yes(b)) -> yes(a && b):
  %Equal.sym(Bool, a, True{}, x) : yes(Bool.and(_, b))
  y

def bounded(+xs: I.Octets, +h: yes(F.digits(xs))) -> M.bounded(xs, 256n):
  match xs:
    case Nil{}: Unit{}
    case x <> rest:
      +a = Nat.is_lt(x, 256n)
      +b = F.digits(rest)
      (B.eq_true_of_and_left(a, b, h), bounded(rest, B.eq_true_of_and_right(a, b, h)))

def width(+xs: I.Octets, +h: yes(F.sized(xs, 32n))) -> W.word(xs):
  +a = F.digits(xs)
  +b = Nat.is_eq(W.len(xs), 32n)
  both(W.digits(xs), b, W.bounds(xs, bounded(xs, B.eq_true_of_and_left(a, b, h))), B.eq_true_of_and_right(a, b, h))

def number(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}: 0n
    case Some{x}: x

def read_number(+xs: I.Octets, h: yes(F.sized(xs, 32n))) -> {number(Decimal.value(Amount.decimal(xs))) == W.value(xs) : Nat}:
  valid = bounded(xs, B.eq_true_of_and_left(F.digits(xs), Nat.is_eq(W.len(xs), 32n), h))
  Equal.cong(Maybe<&2, Nat>, Nat, number, Decimal.value(Amount.decimal(xs)), Some{W.value(xs)}, Decimal.decimal(xs, valid))

def decimal(+x: I.Octets, +y: I.Octets, +hx: yes(F.sized(x, 32n)), +hy: yes(F.sized(y, 32n)),
    eq: {Amount.decimal(x) == Amount.decimal(y) : String}) -> {x == y : I.Octets}:
  +v = W.value(x)
  +w = W.value(y)
  same : {v == w : Nat} = (
    %read_number(x, hx) : {_ == w : Nat}
    %read_number(y, hy) : {number(Decimal.value(Amount.decimal(x))) == _ : Nat}
    %eq : {number(Decimal.value(Amount.decimal(x))) == number(Decimal.value(_)) : Nat}
    {==})
  A.exact(x, y, (%Equal.sym(Bool, I.equal_bytes(x, y), Nat.is_eq(v, w), W.same(x, y, width(x, hx), width(y, hy))) : yes(_)
    %same : yes(Nat.is_eq(v, _))
    N.is_eq_refl(v)))

def read_address(+x: I.Octets, +m: Maybe<&2, I.Octets>, ok: yes(F.decoded(x, m))) -> {m == Some{x} : Maybe<&2, I.Octets>}:
  match m:
    case None{}: Empty.absurd({m == Some{x} : Maybe<&2, I.Octets>}, B.false_ne_true()(ok))
    case Some{y}:
      %A.exact(x, y, ok) : {Some{_} == Some{x} : Maybe<&2, I.Octets>}
      {==}

def drop(n: Nat, s: String) -> String:
  match n s:
    case 0n _: s
    case 1n+_ SNil{}: ""
    case 1n+p SCon{_, tail}: drop(p, tail)

def line(xs: List<&2, String>, i: Nat) -> String:
  match xs i:
    case Nil{} _: ""
    case x <> _ 0n: x
    case _ <> rest 1n+p: line(rest, p)

def field(+a: List<&2, String>, +b: List<&2, String>, +i: Nat, +skip: Nat, same: {a == b : List<&2, String>}) ->
    {drop(skip, line(a, i)) == drop(skip, line(b, i)) : String}:
  Equal.cong(List<&2, String>, String, xs => drop(skip, line(xs, i)), a, b, same)

def bytes(m: Maybe<&2, I.Octets>) -> I.Octets:
  match m:
    case None{}: []
    case Some{xs}: xs

def same_address(+x: I.Octets, +y: I.Octets, a: {D.hex(D.hex_encode(x)) == Some{x} : Maybe<&2, I.Octets>},
    b: {D.hex(D.hex_encode(y)) == Some{y} : Maybe<&2, I.Octets>}, eq: {D.hex_encode(x) == D.hex_encode(y) : String}) -> {x == y : I.Octets}:
  Equal.cong(Maybe<&2, I.Octets>, I.Octets, bytes, Some{x}, Some{y}, (
    %a : {_ == Some{y} : Maybe<&2, I.Octets>}
    %b : {D.hex(D.hex_encode(x)) == _ : Maybe<&2, I.Octets>}
    Equal.cong(String, Maybe<&2, I.Octets>, z => D.hex(z), D.hex_encode(x), D.hex_encode(y), eq)))
