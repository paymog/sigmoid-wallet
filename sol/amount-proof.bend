import Base
import ../amount-math.bend as M
import ../amount-word.bend as W
import ../amount-word-proof.bend as P
import bend-kit-int@0.2.0.0/int.bend as Int
import ../amount-display-proof.bend as Display
import ../amount-proof.bend as D
import ./message.bend as Message

def eight_octets(+xs: M.Octets, e: {List.length(&2, Nat, xs) == 8n : Nat}, valid: M.bounded(xs, 256n)) ->
  {Int.U64.to_nat(Message.amount.word(xs)) == M.little(xs, 256n) : Nat}:
  %e : {Word.to_nat(W.width(_), W.from_le(_, xs)) == M.little(xs, 256n) : Nat}
  P.from_le(xs, valid)

def amount_display(+xs: M.Octets, e: {List.length(&2, Nat, xs) == 8n : Nat}, valid: M.bounded(xs, 256n)) ->
  {D.value(W.show(Message.amount.word(xs))) == Some{M.little(xs, 256n)} : Maybe<&2, Nat>}:
  %eight_octets(xs, e, valid) : {D.value(W.show(Message.amount.word(xs))) == Some{_} : Maybe<&2, Nat>}
  Display.show(Message.amount.word(xs))
