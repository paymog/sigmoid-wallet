import Base
import ./sol-budget.bend as B
import bend-kit-int@0.2.0.0/int.bend as Int

def funded(+ok: Bool, +amount: Int.U64, +funds: Int.U64, +fee: Int.U64) ->
  {B.remaining(ok, amount, funds, fee) == (ok && Int.U64.is_le(fee, Int.U64.sub(funds, amount))) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

law native:
  for +amount: Int.U64
  for +funds: Int.U64
  for +fee: Int.U64
  for +cap: Int.U64
  {B.budget(Some{amount}, funds, fee, cap) ==
    (Int.U64.is_le(fee, cap) && (Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, funds) && Int.U64.is_le(fee, Int.U64.sub(funds, amount)))) : Bool}

def native(amount, funds, fee, cap):
  %funded(B.units(amount, funds), amount, funds, fee) : {B.budget(Some{amount}, funds, fee, cap) == Bool.and(Int.U64.is_le(fee, cap), _) : Bool}
  {==}

law spl:
  for +amount: Int.U64
  for +tokens: Int.U64
  for +funds: Int.U64
  for +fee: Int.U64
  for +cap: Int.U64
  {(B.units(amount, tokens) && B.budget(None{}, funds, fee, cap)) ==
   ((Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, tokens)) && (Int.U64.is_le(fee, cap) && Int.U64.is_le(fee, funds))) : Bool}

def spl(amount, tokens, funds, fee, cap):
  {==}
