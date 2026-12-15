import Base
import ./select.bend as S
import ./ledger.bend as L
import ./payment.bend as P
import ../bitcoin/tx.bend as Tx
import bend-mathlib@0.8.0.0/bool.bend as B
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int

def distinct(xs: S.Inputs) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{S.Input{key, _, _, +available}, +rest}:
      {available == True{} : Bool} & {S.absent(rest, key) == True{} : Bool} & distinct(rest)

def conserved(sum: Maybe<&2, Int.U64>, paid: Int.U64, cap: Int.U64, +fee: Int.U64, change: Int.U64) -> Type:
  match sum:
    case None{}:
      Empty
    case Some{value}:
      {Int.U64.is_eq(value, Int.U64.add(paid, Int.U64.add(change, fee))) == True{} : Bool} & {Int.U64.is_le(fee, cap) == True{} : Bool}

def guarantees(plan: S.Plan, paid: Int.U64, cap: Int.U64) -> Type:
  S.Plan{+rows, fee, change} = plan
  distinct(rows) & conserved(S.total(rows, Some{Int.U64.from_u32(0)}), paid, cap, Intent.amount(fee), Intent.amount(change))

def rejected(m: Maybe<&2, S.Plan>, paid: Int.U64, cap: Int.U64) -> Type:
  match m:
    case None{}:
      Unit
    case Some{plan}:
      {S.safe(plan, paid, cap) == False{} : Bool}

def result(m: Maybe<&2, S.Plan>, paid: Int.U64, cap: Int.U64, proposal: Maybe<&2, S.Plan>) -> Type:
  match m:
    case None{}:
      rejected(proposal, paid, cap)
    case Some{+plan}:
      {proposal == Some{plan} : Maybe<&2, S.Plan>} & guarantees(plan, paid, cap)

law selection:
  for +coins: S.Inputs
  for +outputs: List<&2, Tx.TxOut>
  for +paid: Int.U64
  for +rate: Nat
  for +cap: Int.U64
  for +tap: Bool
  result(S.select(coins, P.Payment{outputs, paid, rate, cap}, tap), paid, cap, S.candidate(coins, P.Payment{outputs, paid, rate, cap}, tap))

def inputs(+xs: S.Inputs, +h: {S.valid(xs) == True{} : Bool}) -> distinct(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{S.Input{+key, +amount, _, +available}, +tail}:
      +positive = Bool.not(Int.U64.is_zero(amount))
      +absent = S.absent(tail, key)
      +p = B.eq_true_of_and_left(available && positive && absent, S.valid(tail), h)
      rest = B.eq_true_of_and_right(available && positive && absent, S.valid(tail), h)
      q = B.eq_true_of_and_left(available && positive, absent, p)
      unique = B.eq_true_of_and_right(available && positive, absent, p)
      eligible = B.eq_true_of_and_left(available, positive, q)
      (eligible, unique, inputs(tail, rest))

def money(+sum: Maybe<&2, Int.U64>, +paid: Int.U64, +cap: Int.U64, +fee: Tx.Sats, +change: Tx.Sats, h: {S.funded(sum, paid, cap, fee, change) == True{} : Bool}) -> conserved(sum, paid, cap, Intent.amount(fee), Intent.amount(change)):
  match sum:
    case None{}:
      B.false_ne_true()(h)
    case Some{+value}:
      +enough = Int.U64.is_le(paid, value) && Int.U64.is_le(Intent.amount(change), Int.U64.sub(value, paid))
      +eq = Int.U64.is_eq(value, Int.U64.add(paid, Int.U64.add(Intent.amount(change), Intent.amount(fee))))
      +bounded = Int.U64.is_le(Intent.amount(fee), cap)
      +a = B.eq_true_of_and_left(enough && eq && bounded, Int.U64.is_le(cap, Intent.max.money()), h)
      b = B.eq_true_of_and_left(enough && eq, bounded, a)
      fee_ok = B.eq_true_of_and_right(enough && eq, bounded, a)
      sum_ok = B.eq_true_of_and_right(enough, eq, b)
      (sum_ok, fee_ok)

def sound(+plan: S.Plan, +paid: Int.U64, +cap: Int.U64, +h: {S.safe(plan, paid, cap) == True{} : Bool}) -> guarantees(plan, paid, cap):
  match plan:
    case S.Plan{+xs, +fee, +change}:
      +sum = S.total(xs, Some{Int.U64.from_u32(0)})
      a = B.eq_true_of_and_left(S.valid(xs), S.funded(sum, paid, cap, fee, change), h)
      b = B.eq_true_of_and_right(S.valid(xs), S.funded(sum, paid, cap, fee, change), h)
      (inputs(xs, a), money(sum, paid, cap, fee, change, b))

def checked(+ok: Bool, +plan: S.Plan, +paid: Int.U64, +cap: Int.U64, h: {S.safe(plan, paid, cap) == ok : Bool}) ->
  result(Bool.pick(Maybe<&2, S.Plan>, ok, Some{plan}, None{}), paid, cap, Some{plan}):
  match ok:
    case True{}:
      ({==}, sound(plan, paid, cap, h))
    case False{}:
      h

def check(+candidate: Maybe<&2, S.Plan>, outputs: List<&2, Tx.TxOut>, +paid: Int.U64, rate: Nat, +cap: Int.U64) ->
  result(S.verify(candidate, P.Payment{outputs, paid, rate, cap}), paid, cap, candidate):
  match candidate:
    case None{}:
      Unit{}
    case Some{+plan}:
      checked(S.safe(plan, paid, cap), plan, paid, cap, {==})

def selection(coins, outputs, paid, rate, cap, tap):
  check(S.candidate(coins, P.Payment{outputs, paid, rate, cap}, tap), outputs, paid, rate, cap)

law first_fit:
  for +point: String
  for +value: Int.U64
  for +kind: Bool
  for +rest: S.Inputs
  for +payment: P.Payment
  for +tap: Bool
  for +proposal: S.Plan
  for fits: {L.add(Int.U64.from_u32(0), value) == Some{value} : Maybe<&2, Int.U64>}
  for priced: {S.proposal(payment, [S.Input{point, value, kind, True{}}], value, Bool.pick(Nat, kind, 0n, 1n), Bool.pick(Nat, kind, 1n, 0n), tap) == Some{proposal} : Maybe<&2, S.Plan>}
  {S.select(S.Input{point, value, kind, True{}} <> rest, payment, tap) == S.verify(Some{proposal}, payment) : Maybe<&2, S.Plan>}

def first_fit(point, value, kind, rest, payment, tap, proposal, fits, priced):
  +one : S.Inputs = [S.Input{point, value, kind, True{}}]
  +a = Bool.pick(Nat, kind, 0n, 1n)
  +b = Bool.pick(Nat, kind, 1n, 0n)
  %Equal.sym(Maybe<&2, Int.U64>, L.add(Int.U64.from_u32(0), value), Some{value}, fits) :
    {S.verify(S.extend(_, payment, one, a, b, tap, n => S.search(rest, payment, one, n, a, b, tap)), payment) == S.verify(Some{proposal}, payment) : Maybe<&2, S.Plan>}
  %Equal.sym(Maybe<&2, S.Plan>, S.proposal(payment, one, value, a, b, tap), Some{proposal}, priced) :
    {S.verify(S.choose(_, u => S.search(rest, payment, one, value, a, b, tap)), payment) == S.verify(Some{proposal}, payment) : Maybe<&2, S.Plan>}
  {==}
