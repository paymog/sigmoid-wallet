import Base
import ./payment.bend as P
import ./ledger.bend as L
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int

type Input is Data:
  Input{point: String, value: Int.U64, tap: Bool, available: Bool}

def Inputs() -> Data:
  List<&2, Input>

type Plan is Data:
  Plan{selected: Inputs, fee: Tx.Sats, change: Tx.Sats}

def absent(xs: Inputs, +key: String) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Input{p, _, _, _}, rest}:
      Bool.not(String.eq(key, p)) && absent(rest, key)

def valid(xs: Inputs) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Input{key, value, _, available}, +tail}:
      available && Bool.not(Int.U64.is_zero(value)) && absent(tail, key) && valid(tail)

def total(xs: Inputs, sum: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  match xs sum:
    case Nil{} _:
      sum
    case Con{_, _} None{}:
      None{}
    case Con{Input{_, n, _, _}, rest} Some{prior}:
      total(rest, L.add(prior, n))

# Keep fee and change split across calls to avoid bendlang/bend#1069.
def required(paid: Int.U64, fee: Tx.Sats, change: Tx.Sats) -> Int.U64:
  Int.U64.add(paid, Int.U64.add(Intent.amount(change), Intent.amount(fee)))

def enough(+value: Int.U64, +paid: Int.U64, change: Tx.Sats) -> Bool:
  Int.U64.is_le(paid, value) && Int.U64.is_le(Intent.amount(change), Int.U64.sub(value, paid))

def exact(+value: Int.U64, +paid: Int.U64, fee: Tx.Sats, +change: Tx.Sats) -> Bool:
  enough(value, paid, change) && Int.U64.is_eq(value, required(paid, fee, change))

def funded(sum: Maybe<&2, Int.U64>, paid: Int.U64, +cap: Int.U64, +fee: Tx.Sats, change: Tx.Sats) -> Bool:
  match sum:
    case None{}:
      False{}
    case Some{+value}:
      exact(value, paid, fee, change) && Int.U64.is_le(Intent.amount(fee), cap) && Int.U64.is_le(cap, Intent.max.money())

def safe(plan: Plan, paid: Int.U64, cap: Int.U64) -> Bool:
  Plan{+xs, fee, change} = plan
  valid(xs) && funded(total(xs, Some{Int.U64.from_u32(0)}), paid, cap, fee, change)

def outputs(payment: P.Payment) -> List<&2, Tx.TxOut>:
  P.Payment{outs, _, _, _} = payment
  outs

# units is the weight bound without a change output. tap selects a 43-byte change output.
def priced(+payment: P.Payment, +inputs: Inputs, +sum: Int.U64, +units: Nat, +tap: Bool) -> Maybe<&2, Plan>:
  P.Payment{+outs, paid, +rate, cap} = payment
  +target = P.halves(paid)
  +limit = P.halves(cap)
  enough = Int.U64.is_le(Intent.amount(target), sum)
  +left = Int.U64.sub(sum, Intent.amount(target))
  +extra = Bool.pick(Nat, tap, 172n, 124n)
  +count = List.length(&2, Tx.TxOut, outs)
  +larger = Nat.add(extra, Nat.add(units, Bool.pick(Nat, Nat.is_eq(count, 252n), 8n, 0n)))
  +with_change = P.cost(rate, larger)
  +can_return = Int.U64.is_le(Int.U64.add(with_change, P.dust(tap)), left)
  +fee = P.halves(Bool.pick(Int.U64, can_return, with_change, left))
  change = P.halves(Bool.pick(Int.U64, can_return, Int.U64.sub(left, with_change), Int.U64.from_u32(0)))
  +size = Bool.pick(Nat, can_return, larger, units)
  ok = enough && Int.U64.is_le(P.cost(rate, size), Intent.amount(fee)) && P.within(Intent.amount(target), Intent.amount(limit), rate, size) && Int.U64.is_le(Intent.amount(fee), Intent.amount(limit))
  Bool.pick(Maybe<&2, Plan>, ok, Some{Plan{inputs, fee, change}}, None{})

def proposal(+payment: P.Payment, +inputs: Inputs, +sum: Int.U64, +w: Nat, +t: Nat, +tap: Bool) -> Maybe<&2, Plan>:
  priced(payment, inputs, sum, P.weight(w, t, outputs(payment)), tap)

def choose(found: Maybe<&2, Plan>, next: Unit -> Maybe<&2, Plan>) -> Maybe<&2, Plan>:
  match found:
    case Some{p}:
      Some{p}
    case None{}:
      next(Unit{})

def extend(sum: Maybe<&2, Int.U64>, +payment: P.Payment, +selected: Inputs, +w: Nat, +t: Nat, +tap: Bool, next: Int.U64 -> Maybe<&2, Plan>) -> Maybe<&2, Plan>:
  match sum:
    case None{}:
      None{}
    case Some{+n}:
      choose(proposal(payment, selected, n, w, t, tap), u => next(n))

def search(xs: Inputs, +payment: P.Payment, +selected: Inputs, +sum: Int.U64, +w: Nat, +t: Nat, +tap: Bool) -> Maybe<&2, Plan>:
  match xs:
    case Nil{}:
      None{}
    case Con{Input{_, _, _, False{}}, tail}:
      search(tail, payment, selected, sum, w, t, tap)
    case Con{Input{+key, +value, +tr, True{}}, tail}:
      +more : Inputs = Input{key, value, tr, True{}} <> selected
      +a = Bool.pick(Nat, tr, w, 1n+w)
      +b = Bool.pick(Nat, tr, 1n+t, t)
      extend(L.add(sum, value), payment, more, a, b, tap, n => search(tail, payment, more, n, a, b, tap))

def candidate(xs: Inputs, payment: P.Payment, tap: Bool) -> Maybe<&2, Plan>:
  search(xs, payment, [], Int.U64.from_u32(0), 0n, 0n, tap)

def verify(result: Maybe<&2, Plan>, payment: P.Payment) -> Maybe<&2, Plan>:
  match result payment:
    case None{} _:
      None{}
    case Some{+plan} P.Payment{_, paid, _, cap}:
      Bool.pick(Maybe<&2, Plan>, safe(plan, paid, cap), Some{plan}, None{})

def select(xs: Inputs, +payment: P.Payment, tap: Bool) -> Maybe<&2, Plan>:
  verify(candidate(xs, payment, tap), payment)
