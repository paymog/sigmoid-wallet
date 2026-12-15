import Base
import ./replacement.bend as R
import ./payment.bend as Payment
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/bool.bend as B

law recipients_and_budget:
  for +inputs: List<&2, Tx.TxIn>
  for +recipients: List<&2, Tx.TxOut>
  for +script: List<&2, Nat>
  for +change: Tx.Sats
  for +old: Tx.Sats
  for +fee: Tx.Sats
  for +cap: Tx.Sats
  for +tap: Bool
  {R.replace(R.Original{inputs, recipients, script, change, old}, fee, cap, tap) ==
    Bool.pick(Maybe<&2, Tx.Tx>, R.signals(inputs) &&
      (Int.U64.is_lt(Intent.amount(old), Intent.amount(fee)) && Int.U64.is_le(Intent.amount(fee), Intent.amount(cap)) &&
       Int.U64.is_le(Int.U64.sub(Intent.amount(fee), Intent.amount(old)), Intent.amount(change)) &&
       Int.U64.is_le(Payment.dust(tap), Intent.amount(Payment.halves(Int.U64.sub(Intent.amount(change), Int.U64.sub(Intent.amount(fee), Intent.amount(old))))))),
      Some{Tx.Tx{2n, inputs, List.append(&2, Tx.TxOut, recipients,
        [Tx.TxOut{Payment.halves(Int.U64.sub(Intent.amount(change), Int.U64.sub(Intent.amount(fee), Intent.amount(old)))), script}]), 0n}}, None{}) : Maybe<&2, Tx.Tx>}

def recipients_and_budget(inputs, recipients, script, change, old, fee, cap, tap):
  {==}

def bounded(fee: Maybe<&2, Int.U64>, +next: Tx.Sats, +cap: Tx.Sats) -> Type:
  match fee:
    case None{}:
      Empty
    case Some{+value}:
      {Int.U64.is_eq(value, Intent.amount(next)) == True{} : Bool} & {Int.U64.is_le(value, Intent.amount(cap)) == True{} : Bool}

def accounted(total: Maybe<&2, Int.U64>, paid: Tx.Sats, next: Tx.Sats, cap: Tx.Sats) -> Type:
  match total:
    case None{}:
      Empty
    case Some{sent}:
      bounded(Intent.fee(Intent.amount(paid), sent), next, cap)

law actual_fee:
  for +version: Nat
  for +inputs: List<&2, Tx.TxIn>
  for +outputs: List<&2, Tx.TxOut>
  for +lock: Nat
  for +paid: Tx.Sats
  for +next: Tx.Sats
  for +cap: Tx.Sats
  for ok: {R.checked(Tx.Tx{version, inputs, outputs, lock}, paid, next, cap) == True{} : Bool}
  accounted(Intent.total(outputs), paid, next, cap)

def bound(+fee: Maybe<&2, Int.U64>, +next: Tx.Sats, +cap: Tx.Sats, +h: {R.within(fee, next, cap) == True{} : Bool}) -> bounded(fee, next, cap):
  match fee:
    case None{}:
      B.false_ne_true()(h)
    case Some{+value}:
      +same = Int.U64.is_eq(value, Intent.amount(next))
      +under = Int.U64.is_le(value, Intent.amount(cap))
      (B.eq_true_of_and_left(same, under, h), B.eq_true_of_and_right(same, under, h))

def account(+total: Maybe<&2, Int.U64>, +paid: Tx.Sats, +next: Tx.Sats, +cap: Tx.Sats, h: {R.verify(total, paid, next, cap) == True{} : Bool}) -> accounted(total, paid, next, cap):
  match total:
    case None{}:
      B.false_ne_true()(h)
    case Some{sent}:
      bound(Intent.fee(Intent.amount(paid), sent), next, cap, h)

def actual_fee(version, inputs, outputs, lock, paid, next, cap, ok):
  account(Intent.total(outputs), paid, next, cap, ok)
