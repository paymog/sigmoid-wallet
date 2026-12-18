import Base
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as Intent
import ./payment.bend as Payment
import bend-kit-int@0.2.0.0/int.bend as Int

type Original is Data:
  Original{inputs: List<&2, Tx.TxIn>, recipients: List<&2, Tx.TxOut>, script: List<&2, Nat>, change: Tx.Sats, fee: Tx.Sats}

def signals(xs: List<&2, Tx.TxIn>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Tx.TxIn{_, _, sequence, _}, rest}:
      Nat.is_lt(sequence, 4294967294n) || signals(rest)

def outputs(recipients: List<&2, Tx.TxOut>, script: List<&2, Nat>, amount: Tx.Sats) -> List<&2, Tx.TxOut>:
  List.append(&2, Tx.TxOut, recipients, [Tx.TxOut{amount, script}])

def remaining(change: Tx.Sats, fee: Tx.Sats, next: Tx.Sats) -> Tx.Sats:
  Payment.halves(Int.U64.sub(Intent.amount(change), Int.U64.sub(Intent.amount(next), Intent.amount(fee))))

def allowed(+change: Tx.Sats, +fee: Tx.Sats, +next: Tx.Sats, cap: Tx.Sats, tap: Bool) -> Bool:
  +delta = Int.U64.sub(Intent.amount(next), Intent.amount(fee))
  Int.U64.is_lt(Intent.amount(fee), Intent.amount(next)) && Int.U64.is_le(Intent.amount(next), Intent.amount(cap)) && Int.U64.is_le(delta, Intent.amount(change)) && Int.U64.is_le(Payment.dust(tap), Intent.amount(remaining(change, fee, next)))

def within(actual: Maybe<&2, Int.U64>, next: Tx.Sats, cap: Tx.Sats) -> Bool:
  match actual:
    case None{}:
      False{}
    case Some{+value}:
      Int.U64.is_eq(value, Intent.amount(next)) && Int.U64.is_le(value, Intent.amount(cap))

def verify(sum: Maybe<&2, Int.U64>, paid: Tx.Sats, next: Tx.Sats, cap: Tx.Sats) -> Bool:
  match sum:
    case None{}:
      False{}
    case Some{sent}:
      within(Intent.fee(Intent.amount(paid), sent), next, cap)

def checked(tx: Tx.Tx, paid: Tx.Sats, next: Tx.Sats, cap: Tx.Sats) -> Bool:
  Tx.Tx{_, _, outs, _} = tx
  verify(Intent.total(outs), paid, next, cap)

def replace(original: Original, +next: Tx.Sats, cap: Tx.Sats, tap: Bool) -> Maybe<&2, Tx.Tx>:
  Original{+inputs, recipients, script, +change, +fee} = original
  ok = signals(inputs) && allowed(change, fee, next, cap, tap)
  rest = remaining(change, fee, next)
  Bool.pick(Maybe<&2, Tx.Tx>, ok, Some{Tx.Tx{2n, inputs, outputs(recipients, script, rest), 0n}}, None{})

def funded(result: Maybe<&2, Tx.Tx>, paid: Tx.Sats, next: Tx.Sats, cap: Tx.Sats) -> Maybe<&2, Tx.Tx>:
  match result:
    case None{}:
      None{}
    case Some{+tx}:
      Bool.pick(Maybe<&2, Tx.Tx>, checked(tx, paid, next, cap), Some{tx}, None{})

def bump(original: Original, paid: Tx.Sats, +next: Tx.Sats, +cap: Tx.Sats, tap: Bool) -> Maybe<&2, Tx.Tx>:
  funded(replace(original, next, cap, tap), paid, next, cap)
