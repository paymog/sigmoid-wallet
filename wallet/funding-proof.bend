import Base
import ./funding.bend as F
import ./psbt.bend as B
import ./psbt-proof.bend as Wire
import ./select.bend as S
import ./select-proof.bend as Sel
import ./payment.bend as P
import ./ledger.bend as L
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as PSBT
import ../btc/intent.bend as I
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def balance(inputs: Maybe<&2, Int.U64>, outputs: Maybe<&2, Int.U64>, fee: Tx.Sats) -> Type:
  match inputs outputs:
    case Some{+paid} Some{+sent}:
      {Int.U64.is_le(sent, paid) == True{} : Bool} & {Int.U64.is_eq(Int.U64.sub(paid, sent), I.amount(fee)) == True{} : Bool}
    case _ _:
      Empty

def split(+a: Bool, +b: Bool, +h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool} & {b == True{} : Bool}:
  (BoolProof.eq_true_of_and_left(a, b, h), BoolProof.eq_true_of_and_right(a, b, h))

def money(+a: Maybe<&2, Int.U64>, +b: Maybe<&2, Int.U64>, +fee: Tx.Sats, h: {F.balanced(a, b, fee) == True{} : Bool}) -> balance(a, b, fee):
  match a b:
    case Some{+paid} Some{+sent}:
      split(Int.U64.is_le(sent, paid), Int.U64.is_eq(Int.U64.sub(paid, sent), I.amount(fee)), h)
    case Some{_} None{}:
      BoolProof.false_ne_true()(h)
    case None{} _:
      BoolProof.false_ne_true()(h)

def guarantee(+funds: List<&2, B.Funding>, +outs: List<&2, Tx.TxOut>, +extra: B.Change, +fee: Tx.Sats, +cap: Int.U64, result: Maybe<&2, PSBT.Psbt>) -> Type:
  match result:
    case None{}:
      {F.valid(F.available(funds), outs, extra, fee, cap) == False{} : Bool}
    case Some{p}:
      +coins = F.available(funds)
      Sel.distinct(coins) & {F.above_dust(extra) == True{} : Bool} & {Int.U64.is_le(I.amount(fee), cap) == True{} : Bool} &
      balance(S.total(coins, Some{Int.U64.from_u32(0)}), I.total(B.append_change(extra, outs)), fee) &
      {Wire.commitment(p) == Some{Tx.serialize.legacy(Tx.Tx{2n, B.inputs(funds), Wire.expected(extra, outs), 0n})} : Maybe<&2, B.Octets>}

def checked(+ok: Bool, +funds: List<&2, B.Funding>, +outs: List<&2, Tx.TxOut>, +extra: B.Change, +fee: Tx.Sats, +cap: Int.U64, +h: {F.valid(F.available(funds), outs, extra, fee, cap) == ok : Bool}) ->
  guarantee(funds, outs, extra, fee, cap, Bool.pick(Unit -> Maybe<&2, PSBT.Psbt>, ok, _ => Some{B.build(funds, outs, extra)}, _ => None{})(Unit{})):
  match ok:
    case False{}:
      h
    case True{}:
      +coins = F.available(funds)
      +inputs = S.total(coins, Some{Int.U64.from_u32(0)})
      +outputs = I.total(B.append_change(extra, outs))
      +a = S.valid(coins)
      +b = F.above_dust(extra)
      +c = Int.U64.is_le(I.amount(fee), cap)
      +d = F.balanced(inputs, outputs, fee)
      +abc = BoolProof.eq_true_of_and_left((a && b) && c, d, h)
      +ab = BoolProof.eq_true_of_and_left(a && b, c, abc)
      (Sel.inputs(coins, BoolProof.eq_true_of_and_left(a, b, ab)), (BoolProof.eq_true_of_and_right(a, b, ab), (BoolProof.eq_true_of_and_right(a && b, c, abc),
        (money(inputs, outputs, fee, BoolProof.eq_true_of_and_right((a && b) && c, d, h)), Wire.payment_preserved(funds, outs, extra)))))

law funded_export:
  for +funds: List<&2, B.Funding>
  for +outs: List<&2, Tx.TxOut>
  for +extra: B.Change
  for +fee: Tx.Sats
  for +cap: Int.U64
  guarantee(funds, outs, extra, fee, cap, F.export(funds, outs, extra, fee, cap))

def funded_export(funds, outs, extra, fee, cap):
  checked(F.valid(F.available(funds), outs, extra, fee, cap), funds, outs, extra, fee, cap, {==})

type Prefix is Data:
  Last{sum: Int.U64}
  More{sum: Int.U64, rest: Prefix}

def fundable(xs: S.Inputs, prefix: Prefix, +pay: P.Payment, +selected: S.Inputs, +sum: Int.U64, +w: Nat, +t: Nat, +tap: Bool, +plan: S.Plan) -> Type:
  match xs prefix:
    case Nil{} _:
      Empty
    case Con{S.Input{_, _, _, False{}}, tail} _:
      fundable(tail, prefix, pay, selected, sum, w, t, tap, plan)
    case Con{S.Input{key, +value, +tr, True{}}, _} Last{+n}:
      {L.add(sum, value) == Some{n} : Maybe<&2, Int.U64>} &
      {S.proposal(pay, S.Input{key, value, tr, True{}} <> selected, n, Bool.pick(Nat, tr, w, 1n+w), Bool.pick(Nat, tr, 1n+t, t), tap) == Some{plan} : Maybe<&2, S.Plan>}
    case Con{S.Input{+key, +value, +tr, True{}}, tail} More{+n, rest}:
      +more : S.Inputs = S.Input{key, value, tr, True{}} <> selected
      +a = Bool.pick(Nat, tr, w, 1n+w)
      +b = Bool.pick(Nat, tr, 1n+t, t)
      {L.add(sum, value) == Some{n} : Maybe<&2, Int.U64>} & {S.proposal(pay, more, n, a, b, tap) == None{} : Maybe<&2, S.Plan>} &
      fundable(tail, rest, pay, more, n, a, b, tap, plan)

def first(+xs: S.Inputs, +prefix: Prefix, +pay: P.Payment, +selected: S.Inputs, +sum: Int.U64, +w: Nat, +t: Nat, +tap: Bool, +plan: S.Plan, h: fundable(xs, prefix, pay, selected, sum, w, t, tap, plan)) ->
  {S.search(xs, pay, selected, sum, w, t, tap) == Some{plan} : Maybe<&2, S.Plan>}:
  match xs prefix:
    case Nil{} _:
      Empty.absurd({None{} == Some{plan} : Maybe<&2, S.Plan>}, h)
    case Con{S.Input{_, _, _, False{}}, tail} _:
      first(tail, prefix, pay, selected, sum, w, t, tap, plan, h)
    case Con{S.Input{+key, +value, +tr, True{}}, +tail} Last{+n}:
      (fits, priced) = h
      +more : S.Inputs = S.Input{key, value, tr, True{}} <> selected
      +a = Bool.pick(Nat, tr, w, 1n+w)
      +b = Bool.pick(Nat, tr, 1n+t, t)
      %Equal.sym(Maybe<&2, Int.U64>, L.add(sum, value), Some{n}, fits) : {S.extend(_, pay, more, a, b, tap, v => S.search(tail, pay, more, v, a, b, tap)) == Some{plan} : Maybe<&2, S.Plan>}
      %Equal.sym(Maybe<&2, S.Plan>, S.proposal(pay, more, n, a, b, tap), Some{plan}, priced) : {S.choose(_, u => S.search(tail, pay, more, n, a, b, tap)) == Some{plan} : Maybe<&2, S.Plan>}
      {==}
    case Con{S.Input{+key, +value, +tr, True{}}, +tail} More{+n, rest}:
      (fits, (missed, next)) = h
      +more : S.Inputs = S.Input{key, value, tr, True{}} <> selected
      +a = Bool.pick(Nat, tr, w, 1n+w)
      +b = Bool.pick(Nat, tr, 1n+t, t)
      %Equal.sym(Maybe<&2, Int.U64>, L.add(sum, value), Some{n}, fits) : {S.extend(_, pay, more, a, b, tap, v => S.search(tail, pay, more, v, a, b, tap)) == Some{plan} : Maybe<&2, S.Plan>}
      %Equal.sym(Maybe<&2, S.Plan>, S.proposal(pay, more, n, a, b, tap), None{}, missed) : {S.choose(_, u => S.search(tail, pay, more, n, a, b, tap)) == Some{plan} : Maybe<&2, S.Plan>}
      first(tail, rest, pay, more, n, a, b, tap, plan, next)

law first_fundable:
  for +xs: S.Inputs
  for +prefix: Prefix
  for +outs: List<&2, Tx.TxOut>
  for +paid: Int.U64
  for +rate: Nat
  for +cap: Int.U64
  for +tap: Bool
  for +plan: S.Plan
  for found: fundable(xs, prefix, P.Payment{outs, paid, rate, cap}, [], Int.U64.from_u32(0), 0n, 0n, tap, plan)
  for safe: {S.safe(plan, paid, cap) == True{} : Bool}
  {S.select(xs, P.Payment{outs, paid, rate, cap}, tap) == Some{plan} : Maybe<&2, S.Plan>}

def first_fundable(xs, prefix, outs, paid, rate, cap, tap, plan, found, safe):
  +pay : P.Payment = P.Payment{outs, paid, rate, cap}
  %Equal.sym(Maybe<&2, S.Plan>, S.candidate(xs, pay, tap), Some{plan}, first(xs, prefix, pay, [], Int.U64.from_u32(0), 0n, 0n, tap, plan, found)) : {S.verify(_, pay) == Some{plan} : Maybe<&2, S.Plan>}
  %Equal.sym(Bool, S.safe(plan, paid, cap), True{}, safe) : {Bool.pick(Maybe<&2, S.Plan>, _, Some{plan}, None{}) == Some{plan} : Maybe<&2, S.Plan>}
  {==}
