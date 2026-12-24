import Base
import ../amount.bend as Amount
import ../amount-word.bend as W

type Change<-n: Nat> is Data:
  Gain{amount: Word(n)}
  Loss{amount: Word(n)}

def subtract(up: Bool, +n: Nat, before: Word(n), after: Word(n)) -> Change<n>:
  match up:
    case True{}: Gain{Word.sub(n, after, before)}
    case False{}: Loss{Word.sub(n, before, after)}

def delta(+n: Nat, +before: Word(n), +after: Word(n)) -> Change<n>:
  subtract(Cmp.is_le(Word.cmp(n, before, after)), n, before, after)

def show(change: Change<256n>) -> String:
  match change:
    case Gain{amount}: Amount.decimal(W.octets(32n, amount, []))
    case Loss{amount}: "-" ++ Amount.decimal(W.octets(32n, amount, []))
