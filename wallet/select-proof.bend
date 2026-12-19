import Base
import ./select.bend as S
import ./multifund.bend as MF
import ../amount-word.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lem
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

def low(m: Nat, n: Nat, w: Word(n)) -> Word(m):
  Int.Int.ext(m, n, False{}, w)

def padded(+m: Nat, +n: Nat, +w: Word(n)) ->
  {low(m, 1n+n, Word.shr.pad(n, w)) == low(m, n, w) : Word(m)}:
  match m n w:
    case 0n _ _:
      {==}
    case 1n+p 0n WNil{}:
      {==}
    case 1n+ +p 1n+ +q WCon{+b, +t}:
      %padded(p, q, t) : {low(1n+p, 2n+q, Word.shr.pad(1n+q, WCon{b, t})) == WCon{b, _} : Word(1n+p)}
      {==}

def rejoin(+k: Nat, +m: Nat, +d: Nat, +w: Word(1n+d)) ->
  {W.join(k, m, low(k, 1n+d, w), low(m, 1n+d, Int.Int.shr(1n+d, False{}, k, w))) == low(Nat.add(k, m), 1n+d, w) : Word(Nat.add(k, m))}:
  match k w:
    case 0n _:
      {==}
    case 1n+ +p WCon{+b, +t}:
      +next = Word.shr.pad(d, t)
      +hi = low(m, 1n+d, Int.Int.shr(1n+d, False{}, p, next))
      %padded(p, d, t) : {WCon{b, W.join(p, m, _, hi)} == WCon{b, low(Nat.add(p, m), d, t)} : Word(1n+Nat.add(p, m))}
      %padded(Nat.add(p, m), d, t) : {WCon{b, W.join(p, m, low(p, 1n+d, next), hi)} == WCon{b, _} : Word(1n+Nat.add(p, m))}
      %rejoin(p, m, d, next) : {WCon{b, W.join(p, m, low(p, 1n+d, next), hi)} == WCon{b, _} : Word(1n+Nat.add(p, m))}
      {==}

def full(+n: Nat, +w: Word(n)) -> {low(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+ +p WCon{+b, +t}:
      %full(p, t) : {low(1n+p, 1n+p, WCon{b, t}) == WCon{b, _} : Word(1n+p)}
      {==}

def unpack(+hi: U32, +lo: U32) ->
  {W.halves(U32.to_nat(hi), U32.to_nat(lo)) == W.halves.u32(hi, lo) : Int.U64}:
  %Lem.u32_from_to_nat(hi) : {W.halves(U32.to_nat(hi), U32.to_nat(lo)) == W.halves.u32(_, lo) : Int.U64}
  %Lem.u32_from_to_nat(lo) : {W.halves(U32.to_nat(hi), U32.to_nat(lo)) == W.halves.u32(U32.from_nat(U32.to_nat(hi)), _) : Int.U64}
  {==}

def amount(+x: Int.U64) -> {Intent.amount(P.halves(x)) == x : Int.U64}:
  match x:
    case Int.U64{+w}:
      +hi = Int.U64.to_u32(Int.U64.shr(Int.U64{w}, 32n))
      +lo = Int.U64.to_u32(Int.U64{w})
      %full(64n, w) : {W.halves(U32.to_nat(hi), U32.to_nat(lo)) == Int.U64{_} : Int.U64}
      %rejoin(32n, 32n, 63n, w) : {W.halves(U32.to_nat(hi), U32.to_nat(lo)) == Int.U64{_} : Int.U64}
      unpack(hi, lo)

def larger(+units: Nat, tap: Bool, outs: List<&2, Tx.TxOut>) -> Nat:
  count = List.length(&2, Tx.TxOut, outs)
  Nat.add(Bool.pick(Nat, tap, 172n, 124n), Nat.add(units, Bool.pick(Nat, Nat.is_eq(count, 252n), 8n, 0n)))

def can_return(+left: Int.U64, rate: Nat, size: Nat, tap: Bool) -> Bool:
  Int.U64.is_le(Int.U64.add(P.cost(rate, size), P.dust(tap)), left)

def bounds(plan: S.Plan, xs: S.Inputs, rate: Nat, size: Nat, cap: Int.U64, change: Tx.Sats) -> Type:
  S.Plan{selected, +fee, returned} = plan
  {selected == xs : S.Inputs} & {returned == change : Tx.Sats} &
    {Int.U64.is_le(P.cost(rate, size), Intent.amount(fee)) == True{} : Bool} &
    {Int.U64.is_le(Intent.amount(fee), cap) == True{} : Bool}

def fee_terms(payment: P.Payment, xs: S.Inputs, sum: Int.U64, +units: Nat, +tap: Bool, plan: S.Plan) -> Type:
  P.Payment{outs, paid, +rate, cap} = payment
  +left = Int.U64.sub(sum, Intent.amount(P.halves(paid)))
  +big = larger(units, tap, outs)
  +give = can_return(left, rate, big, tap)
  change = P.halves(Bool.pick(Int.U64, give, Int.U64.sub(left, P.cost(rate, big)), Int.U64.from_u32(0)))
  bounds(plan, xs, rate, Bool.pick(Nat, give, big, units), cap, change)

law fee_floor:
  for +payment: P.Payment
  for +xs: S.Inputs
  for +sum: Int.U64
  for +units: Nat
  for +tap: Bool
  for +plan: S.Plan
  for h: {S.priced(payment, xs, sum, units, tap) == Some{plan} : Maybe<&2, S.Plan>}
  fee_terms(payment, xs, sum, units, tap, plan)

def missing(m: Maybe<&2, S.Plan>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def impossible(-T: Type, +plan: S.Plan, h: {None{} == Some{plan} : Maybe<&2, S.Plan>}) -> T:
  Empty.absurd(T, (%h : missing(_); Unit{}))

def accepted(m: Maybe<&2, S.Plan>, xs: S.Inputs, rate: Nat, size: Nat, cap: Int.U64, change: Tx.Sats) -> Type:
  match m:
    case None{}:
      Empty
    case Some{plan}:
      bounds(plan, xs, rate, size, cap, change)

def priced_guard(+ok: Bool, +xs: S.Inputs, +fee: Tx.Sats, +change: Tx.Sats, +rate: Nat, +size: Nat, +cap: Int.U64, +enough: Bool, +within: Bool, +plan: S.Plan,
    +e: {enough && Int.U64.is_le(P.cost(rate, size), Intent.amount(fee)) && within && Int.U64.is_le(Intent.amount(fee), Intent.amount(P.halves(cap))) == ok : Bool},
    h: {Bool.pick(Maybe<&2, S.Plan>, ok, Some{S.Plan{xs, fee, change}}, None{}) == Some{plan} : Maybe<&2, S.Plan>}) ->
  bounds(plan, xs, rate, size, cap, change):
  match ok:
    case False{}:
      impossible(bounds(plan, xs, rate, size, cap, change), plan, h)
    case True{}:
      +floor = Int.U64.is_le(P.cost(rate, size), Intent.amount(fee))
      +limit = Int.U64.is_le(Intent.amount(fee), Intent.amount(P.halves(cap)))
      +both = B.eq_true_of_and_left(enough && floor && within, limit, e)
      upper = B.eq_true_of_and_right(enough && floor && within, limit, e)
      lower = B.eq_true_of_and_right(enough, floor, B.eq_true_of_and_left(enough && floor, within, both))
      %h : accepted(_, xs, rate, size, cap, change)
      %amount(cap) : bounds(S.Plan{xs, fee, change}, xs, rate, size, _, change)
      ({==}, {==}, lower, upper)

def fee_floor(payment, xs, sum, units, tap, plan, h):
  match payment:
    case P.Payment{+outs, +paid, +rate, +cap}:
      +target = Intent.amount(P.halves(paid))
      +limit = Intent.amount(P.halves(cap))
      +left = Int.U64.sub(sum, target)
      +big = larger(units, tap, outs)
      +give = can_return(left, rate, big, tap)
      +size = Bool.pick(Nat, give, big, units)
      +fee = P.halves(Bool.pick(Int.U64, give, P.cost(rate, big), left))
      change = P.halves(Bool.pick(Int.U64, give, Int.U64.sub(left, P.cost(rate, big)), Int.U64.from_u32(0)))
      +enough = Int.U64.is_le(target, sum)
      +within = P.within(target, limit, rate, size)
      ok = enough && Int.U64.is_le(P.cost(rate, size), Intent.amount(fee)) && within && Int.U64.is_le(Intent.amount(fee), limit)
      priced_guard(ok, xs, fee, change, rate, size, cap, enough, within, plan, {==}, h)

def selected(plan: S.Plan) -> S.Inputs:
  S.Plan{xs, _, _} = plan
  xs

def multi_units(+payment: P.Payment, xs: S.Inputs, k: Nat, size: Nat) -> Nat:
  MF.weight(List.length(&2, S.Input, xs), k, size, S.outputs(payment))

def origin(m: Maybe<&2, S.Plan>, +payment: P.Payment, +k: Nat, +size: Nat) -> Type:
  match m:
    case None{}:
      Unit
    case Some{+plan}:
      Sigma<&1, &1, Int.U64, (sum => {S.priced(payment, selected(plan), sum, multi_units(payment, selected(plan), k, size), True{}) == Some{plan} : Maybe<&2, S.Plan>} : @-sum:Int.U64 -> Type)>

def same_inputs(+payment: P.Payment, +xs: S.Inputs, +sum: Int.U64, +units: Nat, +plan: S.Plan,
    terms: fee_terms(payment, xs, sum, units, True{}, plan)) -> {selected(plan) == xs : S.Inputs}:
  match payment plan:
    case P.Payment{_, _, _, _} S.Plan{_, _, _}:
      (same, rest) = terms
      same

def from_rows(+payment: P.Payment, +xs: S.Inputs, +sum: Int.U64, +k: Nat, +size: Nat, plan: S.Plan) -> Type:
  {S.priced(payment, xs, sum, multi_units(payment, xs, k, size), True{}) == Some{plan} : Maybe<&2, S.Plan>}

def chosen(+m: Maybe<&2, S.Plan>, +payment: P.Payment, +xs: S.Inputs, +sum: Int.U64, +k: Nat, +size: Nat, +rest: Maybe<&2, S.Plan>,
    +e: {S.priced(payment, xs, sum, multi_units(payment, xs, k, size), True{}) == m : Maybe<&2, S.Plan>},
    ih: origin(rest, payment, k, size)) ->
  origin(S.choose(m, u => rest), payment, k, size):
  match m:
    case None{}:
      ih
    case Some{+plan}:
      +units = multi_units(payment, xs, k, size)
      same = same_inputs(payment, xs, sum, units, plan, fee_floor(payment, xs, sum, units, True{}, plan, e))
      (sum, (%Equal.sym(S.Inputs, selected(plan), xs, same) : from_rows(payment, _, sum, k, size, plan); e))

def extended(+total: Maybe<&2, Int.U64>, +payment: P.Payment, +xs: S.Inputs, +k: Nat, +size: Nat, +tail: S.Inputs,
    ih: @n:Int.U64 -> origin(MF.search(tail, payment, xs, n, List.length(&2, S.Input, xs), k, size), payment, k, size)) ->
  origin(MF.step(total, payment, xs, List.length(&2, S.Input, xs), k, size, n => MF.search(tail, payment, xs, n, List.length(&2, S.Input, xs), k, size)), payment, k, size):
  match total:
    case None{}:
      Unit{}
    case Some{+sum}:
      +proposal = S.priced(payment, xs, sum, multi_units(payment, xs, k, size), True{})
      rest = MF.search(tail, payment, xs, sum, List.length(&2, S.Input, xs), k, size)
      chosen(proposal, payment, xs, sum, k, size, rest, {==}, ih(sum))

def searched(+coins: S.Inputs, +payment: P.Payment, +xs: S.Inputs, +sum: Int.U64, +k: Nat, +size: Nat) ->
  origin(MF.search(coins, payment, xs, sum, List.length(&2, S.Input, xs), k, size), payment, k, size):
  match coins:
    case Nil{}:
      Unit{}
    case Con{S.Input{_, _, _, False{}}, +tail}:
      searched(tail, payment, xs, sum, k, size)
    case Con{S.Input{+key, +value, +tr, True{}}, +tail}:
      +more : S.Inputs = S.Input{key, value, tr, True{}} <> xs
      extended(L.add(sum, value), payment, more, k, size, tail, n => searched(tail, payment, more, n, k, size))

def candidate_eq(+candidate: Maybe<&2, S.Plan>, +outs: List<&2, Tx.TxOut>, +paid: Int.U64, +rate: Nat, +cap: Int.U64, +plan: S.Plan,
    h: {S.verify(candidate, P.Payment{outs, paid, rate, cap}) == Some{plan} : Maybe<&2, S.Plan>}) ->
  {candidate == Some{plan} : Maybe<&2, S.Plan>}:
  Pair.fst({candidate == Some{plan} : Maybe<&2, S.Plan>}, guarantees(plan, paid, cap),
    (%h : result(_, paid, cap, candidate); check(candidate, outs, paid, rate, cap)))

def multi_bounds(+pay: P.Payment, +k: Nat, +size: Nat, +plan: S.Plan, source: origin(Some{plan}, pay, k, size)) ->
  &sum:Int.U64 -> from_rows(pay, selected(plan), sum, k, size, plan) & fee_terms(pay, selected(plan), sum, multi_units(pay, selected(plan), k, size), True{}, plan):
  (+sum, +priced) = source
  (sum, priced, fee_floor(pay, selected(plan), sum, multi_units(pay, selected(plan), k, size), True{}, plan, priced))

law multisig_fee_floor:
  for +coins: S.Inputs
  for +payment: P.Payment
  for +k: Nat
  for +size: Nat
  for +plan: S.Plan
  for h: {MF.select(coins, payment, k, size) == Some{plan} : Maybe<&2, S.Plan>}
  exs sum: Int.U64
  {S.priced(payment, selected(plan), sum, multi_units(payment, selected(plan), k, size), True{}) == Some{plan} : Maybe<&2, S.Plan>} &
    fee_terms(payment, selected(plan), sum, multi_units(payment, selected(plan), k, size), True{}, plan)

def multisig_fee_floor(coins, payment, k, size, plan, h):
  match payment:
    case P.Payment{+outs, +paid, +rate, +cap}:
      +pay : P.Payment = P.Payment{outs, paid, rate, cap}
      eq = candidate_eq(MF.candidate(coins, pay, k, size), outs, paid, rate, cap, plan, h)
      multi_bounds(pay, k, size, plan, (%eq : origin(_, pay, k, size); searched(coins, pay, [], Int.U64.from_u32(0), k, size)))
