import Base
import ./replacement.bend as R
import ./payment.bend as P
import ./package.bend as C
import ./package-proof.bend as Fees
import ./psbt.bend as B
import ../decoding.bend as D
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as I
import bend-kit-int@0.2.0.0/int.bend as Int

def replacement(+ok: Bool, +tx: Tx.Tx, +paid: Tx.Sats, +next: Tx.Sats, +cap: Tx.Sats) ->
  {R.funded(Bool.pick(Maybe<&2, Tx.Tx>, ok, Some{tx}, None{}), paid, next, cap) ==
   Bool.pick(Maybe<&2, Tx.Tx>, Bool.and(ok, R.checked(tx, paid, next, cap)), Some{tx}, None{}) : Maybe<&2, Tx.Tx>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def updated(ins: List<&2, Tx.TxIn>, recipients: List<&2, Tx.TxOut>, script: B.Octets, change: Tx.Sats, old: Tx.Sats, next: Tx.Sats) -> Tx.Tx:
  +delta = Int.U64.sub(I.amount(next), I.amount(old))
  amount = P.halves(Int.U64.sub(I.amount(change), delta))
  Tx.Tx{2n, ins, List.append(&2, Tx.TxOut, recipients, [Tx.TxOut{amount, script}]), 0n}

law replacement_total:
  for +ins: List<&2, Tx.TxIn>
  for +recipients: List<&2, Tx.TxOut>
  for +script: B.Octets
  for +change: Tx.Sats
  for +old: Tx.Sats
  for +next: Tx.Sats
  for +cap: Tx.Sats
  for +paid: Tx.Sats
  for +tap: Bool
  {R.bump(R.Original{ins, recipients, script, change, old}, paid, next, cap, tap) ==
    Bool.pick(Maybe<&2, Tx.Tx>, R.signals(ins) &&
      (Int.U64.is_lt(I.amount(old), I.amount(next)) && Int.U64.is_le(I.amount(next), I.amount(cap)) &&
       Int.U64.is_le(Int.U64.sub(I.amount(next), I.amount(old)), I.amount(change)) &&
       Int.U64.is_le(P.dust(tap), I.amount(R.remaining(change, old, next)))) &&
      R.checked(updated(ins, recipients, script, change, old, next), paid, next, cap),
      Some{updated(ins, recipients, script, change, old, next)}, None{}) : Maybe<&2, Tx.Tx>}

def replacement_total(ins, recipients, script, change, old, next, cap, paid, tap):
  replacement(R.signals(ins) && R.allowed(change, old, next, cap, tap), updated(ins, recipients, script, change, old, next), paid, next, cap)

def aggregate(+ok: Bool, +parent: Tx.Sats, +input: Tx.Sats, +output: Tx.Sats, +cap: Tx.Sats) ->
  {Bool.pick(Unit -> Maybe<&2, Int.U64>, ok, _ => C.actual(parent, input, output, cap), _ => None{})(Unit{}) ==
   Bool.pick(Maybe<&2, Int.U64>, ok, Fees.model(I.amount(parent), I.amount(input), I.amount(output), I.amount(cap)), None{}) : Maybe<&2, Int.U64>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      Fees.exact_package(parent, input, output, cap)

law child_total:
  for +hash: B.Octets
  for +index: Nat
  for +version: Nat
  for +ins: List<&2, Tx.TxIn>
  for +outs: List<&2, Tx.TxOut>
  for +lock: Nat
  for +input: Tx.Sats
  for +script: B.Octets
  for +key: B.Key
  for +recipients: String
  for +parent: Tx.Sats
  for +output: Tx.Sats
  for +cap: Tx.Sats
  {C.child(B.Funding{Tx.OutPoint{hash, index}, Tx.Tx{version, ins, outs, lock}, Tx.TxOut{input, script}, key}, recipients, parent, output, cap) ==
    Bool.pick(Maybe<&2, Int.U64>, Nat.is_eq(1n+index, List.length(&2, Tx.TxOut, outs)) &&
      String.eq(D.hex_encode(Tx.outs(List.take(&2, Tx.TxOut, outs, index))), recipients),
      Fees.model(I.amount(parent), I.amount(input), I.amount(output), I.amount(cap)), None{}) : Maybe<&2, Int.U64>}

def child_total(hash, index, version, ins, outs, lock, input, script, key, recipients, parent, output, cap):
  aggregate(Nat.is_eq(1n+index, List.length(&2, Tx.TxOut, outs)) && String.eq(D.hex_encode(Tx.outs(List.take(&2, Tx.TxOut, outs, index))), recipients), parent, input, output, cap)
