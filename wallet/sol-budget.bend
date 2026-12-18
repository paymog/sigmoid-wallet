import Base
import bend-kit-int@0.2.0.0/int.bend as Int

def units(+amount: Int.U64, available: Int.U64) -> Bool:
  Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, available)

def remaining(ok: Bool, amount: Int.U64, funds: Int.U64, fee: Int.U64) -> Bool:
  match ok:
    case False{}:
      False{}
    case True{}:
      Int.U64.is_le(fee, Int.U64.sub(funds, amount))

def budget(value: Maybe<&2, Int.U64>, +funds: Int.U64, +fee: Int.U64, cap: Int.U64) -> Bool:
  match value:
    case None{}:
      Int.U64.is_le(fee, cap) && Int.U64.is_le(fee, funds)
    case Some{+amount}:
      Int.U64.is_le(fee, cap) && remaining(units(amount, funds), amount, funds, fee)
