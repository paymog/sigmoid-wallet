import Base
import ../sol/shape.bend as H
import ./sol-budget.bend as B
import bend-kit-int@0.2.0.0/int.bend as Int

def funded(+ok: Bool, +amount: Int.U64, +funds: Int.U64, +fee: Word(256n)) ->
  {B.remaining(ok, amount, funds, fee) == (ok && B.fits(fee, Int.U64.sub(funds, amount))) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

law native:
  for +amount: Int.U64
  for +funds: Int.U64
  for +fee: Word(256n)
  for +cap: Int.U64
  for +b: H.Budget
  for +tip: Word(256n)
  for +rent: Word(256n)
  for bill: {H.fees(H.Existing{}, b) == Some{H.Fees{tip, rent, fee}} : Maybe<&2, H.Fees>}
  {B.budget(Some{amount}, funds, H.fees(H.Existing{}, b), cap) ==
    (B.fits(fee, cap) && (Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, funds) && B.fits(fee, Int.U64.sub(funds, amount)))) : Bool}

def native(amount, funds, fee, cap, b, tip, rent, bill):
  %Equal.sym(Maybe<&2, H.Fees>, H.fees(H.Existing{}, b), Some{H.Fees{tip, rent, fee}}, bill) : {B.budget(Some{amount}, funds, _, cap) == (B.fits(fee, cap) && (Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, funds) && B.fits(fee, Int.U64.sub(funds, amount)))) : Bool}
  %funded(B.units(amount, funds), amount, funds, fee) : {B.budget(Some{amount}, funds, Some{H.Fees{tip, rent, fee}}, cap) == Bool.and(B.fits(fee, cap), _) : Bool}
  {==}

law spl:
  for +amount: Int.U64
  for +tokens: Int.U64
  for +funds: Int.U64
  for +fee: Word(256n)
  for +cap: Int.U64
  for +c: H.Creation
  for +b: H.Budget
  for +tip: Word(256n)
  for +rent: Word(256n)
  for bill: {H.fees(c, b) == Some{H.Fees{tip, rent, fee}} : Maybe<&2, H.Fees>}
  {(B.units(amount, tokens) && B.budget(None{}, funds, H.fees(c, b), cap)) ==
   ((Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, tokens)) && (B.fits(fee, cap) && B.fits(fee, funds))) : Bool}

def spl(amount, tokens, funds, fee, cap, c, b, tip, rent, bill):
  %Equal.sym(Maybe<&2, H.Fees>, H.fees(c, b), Some{H.Fees{tip, rent, fee}}, bill) : {(B.units(amount, tokens) && B.budget(None{}, funds, _, cap)) == ((Bool.not(Int.U64.is_zero(amount)) && Int.U64.is_le(amount, tokens)) && (B.fits(fee, cap) && B.fits(fee, funds))) : Bool}
  {==}
