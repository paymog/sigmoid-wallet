import Base
import ./psbt.bend as B
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P

def expected(change: B.Change, outputs: List<&2, Tx.TxOut>) -> List<&2, Tx.TxOut>:
  match change:
    case B.Exact{}:
      outputs
    case B.Reserved{amount, B.OriginKey{_, _, _, script, _, _}}:
      List.append(&2, Tx.TxOut, outputs, [Tx.TxOut{amount, script}])

def commitment(psbt: P.Psbt) -> Maybe<&2, B.Octets>:
  P.Psbt{global, _, _} = psbt
  P.get(global, [0n])

law payment_preserved:
  for +funding: List<&2, B.Funding>
  for +requested: List<&2, Tx.TxOut>
  for +change: B.Change
  {commitment(B.build(funding, requested, change)) == Some{Tx.serialize.legacy(Tx.Tx{2n, B.inputs(funding), expected(change, requested), 0n})} : Maybe<&2, B.Octets>}

def payment_preserved(funding, requested, change):
  match change:
    case B.Exact{}:
      {==}
    case B.Reserved{_, B.OriginKey{_, _, _, _, _, _}}:
      {==}
