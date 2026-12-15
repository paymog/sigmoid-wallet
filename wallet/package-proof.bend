import Base
import ./package.bend as F
import ../btc/intent.bend as I
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

def expected(valid: Bool, fits: Bool, within: Bool, total: Int.U64) -> Maybe<&2, Int.U64>:
  Bool.pick(Maybe<&2, Int.U64>, valid && (fits && within), Some{total}, None{})

def model(+parent: Int.U64, +input: Int.U64, +output: Int.U64, cap: Int.U64) -> Maybe<&2, Int.U64>:
  +fee = Int.U64.sub(input, output)
  +total = Int.U64.add(parent, fee)
  expected(Int.U64.is_le(output, input), Int.U64.is_le(fee, Int.U64.sub(I.max.money(), parent)), Int.U64.is_le(total, cap), total)

law exact_package:
  for +parent: Tx.Sats
  for +input: Tx.Sats
  for +output: Tx.Sats
  for +cap: Tx.Sats
  {F.actual(parent, input, output, cap) == model(I.amount(parent), I.amount(input), I.amount(output), I.amount(cap)) : Maybe<&2, Int.U64>}

def bound(+fits: Bool, +total: Int.U64, +cap: Int.U64) -> {F.limit(I.total.next(fits, total), cap) == expected(True{}, fits, Int.U64.is_le(total, cap), total) : Maybe<&2, Int.U64>}:
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

def fees(+valid: Bool, +parent: Tx.Sats, +fee: Int.U64, +cap: Tx.Sats) ->
  {F.budget(parent, I.total.next(valid, fee), cap) == expected(valid, Int.U64.is_le(fee, Int.U64.sub(I.max.money(), I.amount(parent))), Int.U64.is_le(Int.U64.add(I.amount(parent), fee), I.amount(cap)), Int.U64.add(I.amount(parent), fee)) : Maybe<&2, Int.U64>}:
  match valid:
    case False{}:
      {==}
    case True{}:
      bound(Int.U64.is_le(fee, Int.U64.sub(I.max.money(), I.amount(parent))), Int.U64.add(I.amount(parent), fee), I.amount(cap))

def exact_package(parent, input, output, cap):
  fees(Int.U64.is_le(I.amount(output), I.amount(input)), parent, Int.U64.sub(I.amount(input), I.amount(output)), cap)
