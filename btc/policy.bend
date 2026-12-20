import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import ./intent.bend as I
import ../amount-word.bend as Amount
import ../bitcoin/tx.bend as Tx
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ../spend/decision.bend as G
import bend-kit-int@0.2.0.0/int.bend as Int

def units(a: Int.U64) -> Word(256n):
  Int.U64{w} = a
  Amount.join(64n, 192n, w, Word.zero(192n))

def payments(outs: List<&2, Tx.TxOut>, addresses: List<&2, String>, change: List<&2, Bool>) -> Maybe<&2, List<&2, F.Payment>>:
  match outs addresses change:
    case Nil{} Nil{} Nil{}:
      Some{[]}
    case Con{_, os} Con{_, ids} Con{True{}, cs}:
      payments(os, ids, cs)
    case Con{Tx.TxOut{value, _}, os} Con{id, ids} Con{False{}, cs}:
      do Maybe<&2, List<&2, F.Payment>>:
        rest : List<&2, F.Payment> <- payments(os, ids, cs)
        return F.Payment{id, units(I.amount(value))} <> rest
    case _ _ _:
      None{}

def outpoints(ins: List<&2, Tx.TxIn>) -> List<&2, String>:
  match ins:
    case Nil{}: []
    case Tx.TxIn{Tx.OutPoint{hash, index}, _, _, _} <> rest:
      txid = Bytes.to_hex(Tx.to_bytes(List.reverse(&2, Nat, hash)))
      (txid ++ ":" ++ Nat.show(index)) <> outpoints(rest)

def points(ins: List<&2, Tx.TxIn>) -> List<&2, String>:
  List.sort(~String, ~String.is_le, outpoints(ins))

def evidence(verified: Bool, plan: I.Plan, addresses: List<&2, String>, change: List<&2, Bool>, fee: Int.U64, +network: String, signer: String, own: String) -> Maybe<&2, G.Evidence>:
  match verified:
    case False{}:
      None{}
    case True{}:
      I.Plan{Tx.Tx{_, ins, outs, _}, _} = plan
      do Maybe<&2, G.Evidence>:
        xs : List<&2, F.Payment> <- payments(outs, addresses, change)
        return G.Evidence{F.Facts{network, signer, R.Transfer{}, network, xs, units(fee)}, own, points(ins)}
