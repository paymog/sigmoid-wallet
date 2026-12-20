import Base
import ../sol/shape.bend as H
import ../amount-word.bend as A
import bend-kit-int@0.2.0.0/int.bend as Int

def units(+amount: Int.U64, available: Int.U64) -> Bool:
  Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, available)

def widen(value: Int.U64) -> Word(256n):
  Int.U64{w} = value
  A.join(64n, 192n, w, Word.zero(192n))

def fits(fee: Word(256n), available: Int.U64) -> Bool:
  Cmp.is_le(Word.cmp(256n, fee, widen(available)))

def remaining(ok: Bool, amount: Int.U64, funds: Int.U64, fee: Word(256n)) -> Bool:
  match ok:
    case False{}:
      False{}
    case True{}:
      fits(fee, Int.U64.sub(funds, amount))

def funded(value: Maybe<&2, Int.U64>, +funds: Int.U64, +fee: Word(256n), cap: Int.U64) -> Bool:
  match value:
    case None{}:
      fits(fee, cap) && fits(fee, funds)
    case Some{+amount}:
      fits(fee, cap) && remaining(units(amount, funds), amount, funds, fee)

def budget(value: Maybe<&2, Int.U64>, funds: Int.U64, fees: Maybe<&2, H.Fees>, cap: Int.U64) -> Bool:
  match fees:
    case None{}: False{}
    case Some{H.Fees{_, _, total}}: funded(value, funds, total, cap)
