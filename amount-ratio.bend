import Base
import bend-kit-int@0.2.0.0/int.bend as I

def round(+n: Nat, qr: Word(n) & Word(n)) -> Word(n):
  (+q, r) = qr
  Bool.pick(Unit -> Word(n), I.Int.is_zero(n, r), _ => q, _ => Word.inc(n, q))(Unit{})

def divide(+n: Nat, zero: Bool, product: Maybe<&2, Word(n)>, den: Word(n)) -> Maybe<&2, Word(n)>:
  match zero product:
    case False{} Some{p}:
      Some{round(n, I.Int.udivmod.go(n, p, n, den))}
    case _ _:
      None{}

def convert(+n: Nat, amount: Word(n), num: Word(n), +den: Word(n)) -> Maybe<&2, Word(n)>:
  divide(n, I.Int.is_zero(n, den), I.Int.checked(n, I.Int.mul_ov(n, False{}, amount, num)), den)
