import Base
import ./units.bend as U
import ../hype/amount.bend as Amount
import ../amount.bend as Decimal
import ../amount-math.bend as M
import ../amount-proof.bend as D
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/string.bend as S

law no_rounding:
  for +places: Nat
  for +whole: String
  for +fraction: String
  for excess: {Nat.is_le(String.length(fraction), places) == False{} : Bool}
  {U.scaled(places, whole, fraction) == None{} : Maybe<&2, String>}

def no_rounding(places, whole, fraction, excess):
  ok = Bool.not(String.is_empty(whole)) && Amount.digits(whole) && Amount.digits(fraction)
  text = Decimal.trim(whole ++ fraction ++ String.repeat("0", Nat.sub(places, String.length(fraction))))
  %Equal.sym(Bool, Nat.is_le(String.length(fraction), places), False{}, excess) : {Bool.pick(Maybe<&2, String>, _ && ok, Some{text}, None{}) == None{} : Maybe<&2, String>}
  {==}

def multiply(+k: Nat, value: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  Maybe.map(&2, Nat, Nat, n => Nat.mul(n, M.pow10(k)), value)

def zeros(+k: Nat, +acc: M.Octets) ->
  {D.scan.value(String.repeat("0", k), acc) == Some{Nat.mul(M.little(acc, 10n), M.pow10(k))} : Maybe<&2, Nat>}:
  match k:
    case 0n:
      +n = M.little(acc, 10n)
      %N.mul_one(n) : {Some{_} == Some{Nat.mul(n, 1n)} : Maybe<&2, Nat>}
      {==}
    case 1n+ +p:
      +n = M.little(acc, 10n)
      +pow = M.pow10(p)
      %N.mul_assoc(n, 10n, pow) : {D.scan.value(String.repeat("0", p), 0n <> acc) == Some{_} : Maybe<&2, Nat>}
      %N.mul_comm(10n, n) : {D.scan.value(String.repeat("0", p), 0n <> acc) == Some{Nat.mul(_, pow)} : Maybe<&2, Nat>}
      zeros(p, 0n <> acc)

def step(d: Maybe<&2, Nat>, +s: String, +k: Nat, +acc: M.Octets,
    next: @+n: Nat -> {D.scan.value(s ++ String.repeat("0", k), n <> acc) == multiply(k, D.scan.value(s, n <> acc)) : Maybe<&2, Nat>}) ->
  {Maybe.map(&2, M.Octets, Nat, ds => M.little(ds, 10n), Maybe.bind(&2, Nat, M.Octets, d, n => D.scan(s ++ String.repeat("0", k), n <> acc))) ==
   multiply(k, Maybe.map(&2, M.Octets, Nat, ds => M.little(ds, 10n), Maybe.bind(&2, Nat, M.Octets, d, n => D.scan(s, n <> acc)))) : Maybe<&2, Nat>}:
  match d:
    case None{}: {==}
    case Some{+n}: next(n)

def pad(+s: String, +k: Nat, +acc: M.Octets) ->
  {D.scan.value(s ++ String.repeat("0", k), acc) == multiply(k, D.scan.value(s, acc)) : Maybe<&2, Nat>}:
  match s:
    case SNil{}: zeros(k, acc)
    case SCon{Chr{c}, +tail}: step(D.digit(c), tail, k, acc, +n => pad(tail, k, n <> acc))

def exact(+w: String, +f: String, +k: Nat, result: Maybe<&2, String>) -> Type:
  match result:
    case None{}: Unit
    case Some{text}: {D.value(text) == multiply(k, D.value(w ++ f)) : Maybe<&2, Nat>}

def accepted(ok: Bool, +w: String, +f: String, +k: Nat) ->
  exact(w, f, k, Bool.pick(Maybe<&2, String>, ok, Some{Decimal.trim(w ++ f ++ String.repeat("0", k))}, None{})):
  match ok:
    case False{}: Unit{}
    case True{}:
      +suffix = String.repeat("0", k)
      %Equal.sym(Maybe<&2, Nat>, D.value(Decimal.trim(w ++ f ++ suffix)), D.value(w ++ f ++ suffix), D.trim.value(w ++ f ++ suffix)) : {_ == multiply(k, D.value(w ++ f)) : Maybe<&2, Nat>}
      %S.append_assoc(w, f, suffix) : {D.value(_) == multiply(k, D.value(w ++ f)) : Maybe<&2, Nat>}
      pad(w ++ f, k, [])

law scaled_value:
  for +places: Nat
  for +whole: String
  for +fraction: String
  exact(whole, fraction, Nat.sub(places, String.length(fraction)), U.scaled(places, whole, fraction))

def scaled_value(places, whole, fraction):
  +n = String.length(fraction)
  ok = Bool.not(String.is_empty(whole)) && Amount.digits(whole) && Amount.digits(fraction)
  accepted(Nat.is_le(n, places) && ok, whole, fraction, Nat.sub(places, n))
