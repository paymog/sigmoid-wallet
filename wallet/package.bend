import Base
import ./ledger.bend as L
import ../btc/intent.bend as I
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

def limit(sum: Maybe<&2, Int.U64>, cap: Int.U64) -> Maybe<&2, Int.U64>:
  match sum:
    case None{}:
      None{}
    case Some{+value}:
      Bool.pick(Maybe<&2, Int.U64>, Int.U64.is_le(value, cap), Some{value}, None{})

def budget(parent: Tx.Sats, child: Maybe<&2, Int.U64>, cap: Tx.Sats) -> Maybe<&2, Int.U64>:
  match child:
    case None{}:
      None{}
    case Some{fee}:
      limit(L.add(I.amount(parent), fee), I.amount(cap))

def actual(parent: Tx.Sats, input: Tx.Sats, output: Tx.Sats, cap: Tx.Sats) -> Maybe<&2, Int.U64>:
  budget(parent, I.fee(I.amount(input), I.amount(output)), cap)
