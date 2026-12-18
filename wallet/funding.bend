import Base
import ./psbt.bend as B
import ./select.bend as S
import ./payment.bend as P
import ../bitcoin/psbt.bend as PSBT
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as I
import ../decoding.bend as D
import bend-kit-int@0.2.0.0/int.bend as Int

def available(rows: List<&2, B.Funding>) -> S.Inputs:
  match rows:
    case Nil{}:
      []
    case Con{B.Funding{Tx.OutPoint{id, vout}, _, Tx.TxOut{amount, _}, B.OriginKey{tap, _, _, _, _, _}}, rest}:
      S.Input{D.hex_encode(id) ++ ":" ++ Nat.show(vout), I.amount(amount), tap, True{}} <> available(rest)

def change(amount: Tx.Sats, key: B.Key) -> B.Change:
  match amount:
    case Tx.Sats{0n, 0n}:
      B.Exact{}
    case Tx.Sats{hi, lo}:
      B.Reserved{Tx.Sats{hi, lo}, key}

def above_dust(extra: B.Change) -> Bool:
  match extra:
    case B.Exact{}:
      True{}
    case B.Reserved{amount, B.OriginKey{tap, _, _, _, _, _}}:
      Int.U64.is_le(P.dust(tap), I.amount(amount))

def balanced(inputs: Maybe<&2, Int.U64>, outputs: Maybe<&2, Int.U64>, fee: Tx.Sats) -> Bool:
  match inputs outputs:
    case Some{+paid} Some{+sent}:
      Int.U64.is_le(sent, paid) && Int.U64.is_eq(Int.U64.sub(paid, sent), I.amount(fee))
    case _ _:
      False{}

def valid(+coins: S.Inputs, outs: List<&2, Tx.TxOut>, +extra: B.Change, +fee: Tx.Sats, cap: Int.U64) -> Bool:
  S.valid(coins) && above_dust(extra) && Int.U64.is_le(I.amount(fee), cap) && balanced(S.total(coins, Some{Int.U64.from_u32(0)}), I.total(B.append_change(extra, outs)), fee)

def export(+funds: List<&2, B.Funding>, +outs: List<&2, Tx.TxOut>, +extra: B.Change, fee: Tx.Sats, cap: Int.U64) -> Maybe<&2, PSBT.Psbt>:
  Bool.pick(Unit -> Maybe<&2, PSBT.Psbt>, valid(available(funds), outs, extra, fee, cap), _ => Some{B.build(funds, outs, extra)}, _ => None{})(Unit{})
