import Base
import ./delta.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def exact(+low: Nat, +high: Nat, +amount: Nat) -> Type:
  {Nat.add(low, amount) == high : Nat} & {Nat.is_eq(amount, 0n) == Nat.is_eq(low, high) : Bool}

def applies(+n: Nat, before: Nat, after: Nat, change: D.Change<n>) -> Type:
  match change:
    case D.Gain{amount}: exact(before, after, Word.to_nat(n, amount))
    case D.Loss{amount}: exact(after, before, Word.to_nat(n, amount))

def zero(+low: Nat, +amount: Nat) -> {Nat.is_eq(amount, 0n) == Nat.is_eq(low, Nat.add(low, amount)) : Bool}:
  match low amount:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+p _: zero(p, amount)

def difference(+n: Nat, +a: Word(n), +b: Word(n), +h: N.le(Word.to_nat(n, a), Word.to_nat(n, b))) ->
  exact(Word.to_nat(n, a), Word.to_nat(n, b), Word.to_nat(n, Word.sub(n, b, a))):
  +x = Word.to_nat(n, a)
  +y = Word.to_nat(n, b)
  +m = Nat.sub(y, x)
  %Equal.sym(Nat, Word.to_nat(n, Word.sub(n, b, a)), m, L.word_sub_nat(n, b, a, h)) : exact(x, y, _)
  +eq = N.add_sub_of_le(x, y, h)
  (eq, (%eq : {Nat.is_eq(m, 0n) == Nat.is_eq(x, _) : Bool}; zero(x, m)))

def step(up: Bool, +n: Nat, +a: Word(n), +b: Word(n), h: {Nat.is_le(Word.to_nat(n, a), Word.to_nat(n, b)) == up : Bool}) ->
  applies(n, Word.to_nat(n, a), Word.to_nat(n, b), D.subtract(up, n, a, b)):
  match up:
    case True{}: difference(n, a, b, h)
    case False{}:
      +x = Word.to_nat(n, a)
      +y = Word.to_nat(n, b)
      difference(n, b, a, N.le_of_lt(y, x, N.lt_of_not_le(x, y, h)))

law reconstruct:
  for +n: Nat
  for +before: Word(n)
  for +after: Word(n)
  applies(n, Word.to_nat(n, before), Word.to_nat(n, after), D.delta(n, before, after))

def reconstruct(n, before, after):
  +cmp = Word.cmp(n, before, after)
  +x = Word.to_nat(n, before)
  +y = Word.to_nat(n, after)
  step(Cmp.is_le(cmp), n, before, after, Equal.cong(Cmp, Bool, Cmp.is_le, Nat.cmp(x, y), cmp,
    Equal.sym(Cmp, cmp, Nat.cmp(x, y), L.word_cmp_nat(n, before, after))))
