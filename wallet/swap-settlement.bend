import Base
import ./base-receipt.bend as Fee
import ./delta.bend as Delta
import ../amount-word.bend as Bytes
import ../decoding.bend as D

type History is Data:
  Match{}
  Conflict{}
  Unavailable{}

type Leg<-n: Nat> is Data:
  Missing{}
  Transfer{amount: Word(n), history: History}

type Verdict is Data:
  Unknown{}
  Different{}
  Complete{}

def amounts(i: Cmp, j: Cmp) -> Verdict:
  match i j:
    case EQ{} LT{}: Different{}
    case EQ{} _: Complete{}
    case _ _: Different{}

def verdict(i: Cmp, j: Cmp, a: History, b: History) -> Verdict:
  match a b:
    case Conflict{} _: Unknown{}
    case _ Conflict{}: Unknown{}
    case _ _: amounts(i, j)

def classify(+n: Nat, x: Word(n), y: Word(n), a: Leg<n>, b: Leg<n>) -> Verdict:
  match a b:
    case Transfer{spent, h} Transfer{received, k}: verdict(Word.cmp(n, spent, x), Word.cmp(n, received, y), h, k)
    case _ _: Unknown{}

def word(xs: D.Octets) -> Word(256n):
  Bytes.from_le(32n, List.reverse(&2,Nat,xs))

def difference(preview: D.Octets, actual: Word(256n)) -> Delta.Change<256n>:
  Delta.delta(256n,word(preview),actual)

def agrees(+n: Nat, amount: Word(n), change: Delta.Change<n>) -> Bool:
  match change:
    case Delta.Gain{v}: Cmp.is_eq(Word.cmp(n,amount,v))
    case Delta.Loss{_}: False{}

# Orient both legs as low + amount = high. Equal balances give a gain of zero.
def history(amount: Word(256n), low: Fee.Field, high: Fee.Field) -> History:
  match low high:
    case Some{a} Some{b}:
      change = Delta.delta(256n, word(a), word(b))
      Bool.pick(History,agrees(256n,amount,change),Match{},Conflict{})
    case _ _: Unavailable{}

def movement(spent: Bool, amount: Word(256n), before: Fee.Field, after: Fee.Field) -> History:
  match spent:
    case True{}: history(amount,after,before)
    case False{}: history(amount,before,after)

def evidence(log: Fee.Field, spent: Bool, before: Fee.Field, after: Fee.Field) -> Leg<256n>:
  match log:
    case None{}: Missing{}
    case Some{bytes}:
      +amount = word(bytes)
      Transfer{amount, movement(spent,amount,before,after)}
