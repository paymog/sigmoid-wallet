import Base
import ./facts.bend as F
import ./rules.bend as R
import ./rules-proof.bend as RP
import ./decimal-proof.bend as Decimal
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as S

def payments(+xs: List<&2, F.Payment>) ->
  {F.decode_payments(F.payment_lines(xs)) == Some{xs} : Maybe<&2, List<&2, F.Payment>>}:
  match xs:
    case Nil{}:
      {==}
    case F.Payment{+id, +w} <> +rest:
      %Equal.sym(Maybe<&2, Word(256n)>, R.limit(F.decimal(w)), Some{w}, Decimal.roundtrip(w)) : {F.prepend(id, _, F.decode_payments(F.payment_lines(rest))) == Some{F.Payment{id, w} <> rest} : Maybe<&2, List<&2, F.Payment>>}
      Equal.cong(Maybe<&2, List<&2, F.Payment>>, Maybe<&2, List<&2, F.Payment>>, m => F.prepend(id, Some{w}, m),
        F.decode_payments(F.payment_lines(rest)), Some{rest}, payments(rest))

def decode(+f: F.Facts) -> {F.decode(F.lines(f)) == Some{f} : Maybe<&2, F.Facts>}:
  match f:
    case F.Facts{+net, +id, R.Transfer{}, +name, +xs, +fee}:
      %Equal.sym(Maybe<&2, Word(256n)>, R.limit(F.decimal(fee)), Some{fee}, Decimal.roundtrip(fee)) : {F.assemble(net, id, name, _, F.decode_payments(F.payment_lines(xs))) == Some{F.Facts{net, id, R.Transfer{}, name, xs, fee}} : Maybe<&2, F.Facts>}
      Equal.cong(Maybe<&2, List<&2, F.Payment>>, Maybe<&2, F.Facts>, m => F.assemble(net, id, name, Some{fee}, m),
        F.decode_payments(F.payment_lines(xs)), Some{xs}, payments(xs))

def full(+f: F.Facts) -> {List.is_empty(&2, String, F.lines(f)) == False{} : Bool}:
  match f:
    case F.Facts{_, _, R.Transfer{}, _, _, _}:
      {==}

law roundtrip:
  for +f: F.Facts
  for +ok: {F.valid(f) == True{} : Bool}
  for +safe: {R.safe(F.lines(f)) == True{} : Bool}
  {F.parse(F.show(f)) == Some{f} : Maybe<&2, F.Facts>}

def roundtrip(f, ok, safe):
  +s = F.show(f)
  +ls = F.lines(f)
  +joined = RP.nonempty(ls, safe, full(f))
  %Equal.sym(RP.Lines, String.lines(s), ls, joined) : {F.verify(F.decode(_), s) == Some{f} : Maybe<&2, F.Facts>}
  %Equal.sym(Maybe<&2, F.Facts>, F.decode(ls), Some{f}, decode(f)) : {F.verify(_, s) == Some{f} : Maybe<&2, F.Facts>}
  %Equal.sym(Bool, F.valid(f), True{}, ok) : {F.accept(Bool.and(_, String.eq(s, s)), f) == Some{f} : Maybe<&2, F.Facts>}
  %S.eq_refl_sym(s) : {F.accept(_, f) == Some{f} : Maybe<&2, F.Facts>}
  {==}

def evidence(m: Maybe<&2, F.Facts>, s: String) -> Type:
  match m:
    case None{}:
      Unit
    case Some{f}:
      {F.show(f) == s : String}

def accepted(ok: Bool, +f: F.Facts, +s: String, +e: {Bool.and(F.valid(f), String.eq(F.show(f), s)) == ok : Bool}) -> evidence(F.accept(ok, f), s):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      S.eq_of_eq_true(F.show(f), s, B.eq_true_of_and_right(F.valid(f), String.eq(F.show(f), s), e))

def verified(+m: Maybe<&2, F.Facts>, +s: String) -> evidence(F.verify(m, s), s):
  match m:
    case None{}:
      Unit{}
    case Some{+f}:
      accepted(Bool.and(F.valid(f), String.eq(F.show(f), s)), f, s, {==})

law canonical:
  for +s: String
  for +f: F.Facts
  for +parsed: {F.parse(s) == Some{f} : Maybe<&2, F.Facts>}
  {F.show(f) == s : String}

def canonical(s, f, parsed):
  %parsed : evidence(_, s)
  verified(F.decode(String.lines(s)), s)
