import Base
import ./payment.bend as Payment
import ./multifund.bend as MF
import ./returned.bend as Returned
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int

def scripted(script: Maybe<&2, List<&2, Nat>>, +count: Nat, +outs: List<&2, Tx.TxOut>) -> Nat:
  match script:
    case None{}:
      Payment.weight(count, 0n, outs)
    case Some{+s}:
      MF.weight(count, Returned.threshold(s), Tx.len(s), outs)

# A multisig plan carries its witness script in each input map.
def units(maps: List<&2, List<&2, P.Entry>>, +count: Nat, +outs: List<&2, Tx.TxOut>) -> Nat:
  match maps:
    case Nil{}:
      Payment.weight(count, 0n, outs)
    case Con{m, _}:
      scripted(P.get(m, [5n]), count, outs)

def accepts(old: Tx.Sats, next: Tx.Sats, increment: Nat, units: Nat) -> Bool:
  Int.U64.is_le(Int.U64.add(Intent.amount(old), Payment.cost(increment, units)), Intent.amount(next))
