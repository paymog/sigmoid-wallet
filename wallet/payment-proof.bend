import Base
import ./payment.bend as P
import ./fee-proof.bend as Rounding
import ../btc/intent.bend as Intent
import ../bitcoin/tx.bend as Tx
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-int@0.2.0.0/int.bend as Int

law covers_weight:
  for +wpkh: Nat
  for +tap: Nat
  for +outputs: List<&2, Tx.TxOut>
  N.le(P.weight(wpkh, tap, outputs), Nat.mul(4n, P.vbytes(P.weight(wpkh, tap, outputs))))

def covers_weight(wpkh, tap, outputs):
  Rounding.covers(P.weight(wpkh, tap, outputs), 3n)

def accepts(m: Maybe<&2, P.Payment>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def allowed(sum: Maybe<&2, Int.U64>, cap: Maybe<&2, Int.U64>, +rate: Nat, +units: Nat) -> Bool:
  match sum cap:
    case Some{total} Some{limit}:
      +fee = Int.U64.mul(Int.U64.from_nat(rate), Int.U64.from_nat(Nat.div(Nat.add(units, 3n), 4n)))
      Nat.is_lt(0n, rate) && Nat.is_le(rate, 4294967295n) && Nat.is_le(units, 400000n) && Int.U64.is_le(fee, limit) && Int.U64.is_le(fee, Int.U64.sub(Intent.max.money(), total))
    case _ _:
      False{}

law accepts_exact:
  for +head: Tx.TxOut
  for +tail: List<&2, Tx.TxOut>
  for +cap: String
  for +rate: Nat
  for +wpkh: Nat
  for +tap: Nat
  {accepts(P.build(Some{head <> tail}, Some{rate}, cap, wpkh, tap)) == allowed(Intent.total(head <> tail), P.sats(cap), rate, P.weight(wpkh, tap, head <> tail)) : Bool}

def pick(+ok: Bool, payment: P.Payment) -> {accepts(Bool.pick(Maybe<&2, P.Payment>, ok, Some{payment}, None{})) == ok : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def admission(+total: Maybe<&2, Int.U64>, +cap: Maybe<&2, Int.U64>, +rate: Nat, outputs: List<&2, Tx.TxOut>, +units: Nat) ->
  {accepts(P.finish(total, cap, rate, outputs, units)) == allowed(total, cap, rate, units) : Bool}:
  match total cap:
    case Some{+sum} Some{+limit}:
      pick(P.within(sum, limit, rate, units), P.Payment{outputs, sum, rate, limit})
    case None{} _:
      {==}
    case Some{_} None{}:
      {==}

def accepts_exact(head, tail, cap, rate, wpkh, tap):
  +rows : List<&2, Tx.TxOut> = head <> tail
  admission(Intent.total(rows), P.sats(cap), rate, rows, P.weight(wpkh, tap, rows))
