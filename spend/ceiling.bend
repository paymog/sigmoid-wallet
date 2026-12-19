import Base
import ./rules.bend as R
import ./quote.bend as Q

type Side is Data:
  Payment{}
  Fee{}

type Reason is Data:
  NoRule{}
  BadCap{side: Side}
  Above{side: Side}
  Missing{side: Side}
  Invalid{side: Side}
  WrongAsset{side: Side}
  WrongCurrency{side: Side}
  Expired{side: Side}
  Early{side: Side}
  Overflow{side: Side}
  FiatAbove{side: Side}

type Quotes is Data:
  Quotes{payment: Maybe<&2, Q.Quote>, fee: Maybe<&2, Q.Quote>}

def Errors() -> Data:
  List<&2, Reason>

def require(ok: Bool, why: Reason, rest: Errors) -> Errors:
  match ok:
    case True{}:
      rest
    case False{}:
      why <> rest

def limit(cap: Maybe<&2, Word(256n)>, value: Word(256n), side: Side, why: Reason, rest: Errors) -> Errors:
  match cap:
    case None{}:
      BadCap{side} <> rest
    case Some{max}:
      require(Cmp.is_le(Word.cmp(256n, value, max)), why, rest)

def payment(found: Maybe<&2, R.Asset>, total: Word(256n), rest: Errors) -> Errors:
  match found:
    case None{}:
      NoRule{} <> rest
    case Some{R.Asset{_, _, _, cap, _, _}}:
      limit(R.amount(cap), total, Payment{}, Above{Payment{}}, rest)

def native(+rules: R.Rules, id: String, total: Word(256n), fee: Word(256n), rest: Errors) -> Errors:
  payment(R.find(rules, id), total, limit(R.amount(R.fee(rules)), fee, Fee{}, Above{Fee{}}, rest))

def priced(value: Maybe<&2, Word(256n)>, cap: String, +side: Side, rest: Errors) -> Errors:
  match value:
    case None{}:
      Overflow{side} <> rest
    case Some{v}:
      limit(R.limit(cap), v, side, FiatAbove{side}, rest)

def timed(w: Q.Validity, q: Q.Quote, amount: Word(256n), cap: String, side: Side, rest: Errors) -> Errors:
  match w:
    case Q.Early{}:
      Early{side} <> rest
    case Q.Expired{}:
      Expired{side} <> rest
    case Q.Current{}:
      priced(Q.value(q, amount), cap, side, rest)

def window(start: Maybe<&2, Nat>, end: Maybe<&2, Nat>, now: Nat, q: Q.Quote, amount: Word(256n), cap: String, side: Side, rest: Errors) -> Errors:
  match start end:
    case Some{a} Some{b}:
      timed(Q.window(a, b, now), q, amount, cap, side, rest)
    case _ _:
      Invalid{side} <> rest

def quote(m: Maybe<&2, Q.Quote>, id: String, currency: String, now: Nat, amount: Word(256n), cap: String, +side: Side, rest: Errors) -> Errors:
  match m:
    case None{}:
      Missing{side} <> rest
    case Some{Q.Quote{+asset, +code, num, den, +start, +end}}:
      +q : Q.Quote = Q.Quote{asset, code, num, den, start, end}
      require(Q.valid(q), Invalid{side}, require(String.eq(asset, id), WrongAsset{side}, require(String.eq(code, currency), WrongCurrency{side},
        window(Nat.read(start), Nat.read(end), now, q, amount, cap, side, rest))))

def disabled(f: R.Fiat) -> Bool:
  R.Fiat{code, pay, fee} = f
  String.eq(code, "-") && String.eq(pay, "-") && String.eq(fee, "-")

def fiat(off: Bool, limits: R.Fiat, id: String, network: String, total: Word(256n), fee: Word(256n), +now: Nat, quotes: Quotes) -> Errors:
  match off:
    case True{}:
      []
    case False{}:
      R.Fiat{+code, pay, cost} = limits
      Quotes{p, f} = quotes
      quote(p, id, code, now, total, pay, Payment{}, quote(f, Q.native(network), code, now, fee, cost, Fee{}, []))

def check(+rules: R.Rules, +id: String, +total: Word(256n), +fee: Word(256n), now: Nat, quotes: Quotes) -> Errors:
  +limits = R.fiat(rules)
  native(rules, id, total, fee, fiat(disabled(limits), limits, id, R.network(rules), total, fee, now, quotes))

def allowed(rules: R.Rules, id: String, total: Word(256n), fee: Word(256n), now: Nat, quotes: Quotes) -> Bool:
  List.is_empty(&2, Reason, check(rules, id, total, fee, now, quotes))
