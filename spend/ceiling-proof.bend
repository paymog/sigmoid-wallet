import Base
import ./ceiling.bend as C
import ./quote.bend as Q
import ./rules.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def empty(xs: C.Errors) -> Bool:
  List.is_empty(&2, C.Reason, xs)

def step(ok: Bool, why: C.Reason, +rest: C.Errors, +spec: Bool, ih: {empty(rest) == spec : Bool}) ->
  {empty(C.require(ok, why, rest)) == Bool.and(ok, spec) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      ih

def under(cap: Maybe<&2, Word(256n)>, value: Word(256n)) -> Bool:
  match cap:
    case None{}:
      False{}
    case Some{max}:
      Nat.is_le(Word.to_nat(256n, value), Word.to_nat(256n, max))

def limit(+cap: Maybe<&2, Word(256n)>, +value: Word(256n), +s: C.Side, +why: C.Reason, +rest: C.Errors, +spec: Bool,
  ih: {empty(rest) == spec : Bool}) -> {empty(C.limit(cap, value, s, why, rest)) == Bool.and(under(cap, value), spec) : Bool}:
  match cap:
    case None{}:
      {==}
    case Some{+max}:
      %L.word_cmp_nat(256n, value, max) : {empty(C.limit(Some{max}, value, s, why, rest)) == Bool.and(Cmp.is_le(_), spec) : Bool}
      step(Cmp.is_le(Word.cmp(256n, value, max)), why, rest, spec, ih)

def within(found: Maybe<&2, R.Asset>, total: Word(256n)) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{R.Asset{_, _, _, cap, _, _}}:
      under(R.amount(cap), total)

def payment(+found: Maybe<&2, R.Asset>, +total: Word(256n), +rest: C.Errors, +spec: Bool, ih: {empty(rest) == spec : Bool}) ->
  {empty(C.payment(found, total, rest)) == Bool.and(within(found, total), spec) : Bool}:
  match found:
    case None{}:
      {==}
    case Some{R.Asset{_, _, _, +cap, _, _}}:
      limit(R.amount(cap), total, C.Payment{}, C.Above{C.Payment{}}, rest, spec, ih)

def native(+r: R.Rules, +id: String, +total: Word(256n), +fee: Word(256n), +rest: C.Errors, +spec: Bool, ih: {empty(rest) == spec : Bool}) ->
  {empty(C.native(r, id, total, fee, rest)) == Bool.and(within(R.find(r, id), total), Bool.and(under(R.amount(R.fee(r)), fee), spec)) : Bool}:
  +cap = R.amount(R.fee(r))
  payment(R.find(r, id), total, C.limit(cap, fee, C.Fee{}, C.Above{C.Fee{}}, rest), Bool.and(under(cap, fee), spec),
    limit(cap, fee, C.Fee{}, C.Above{C.Fee{}}, rest, spec, ih))

def valued(m: Maybe<&2, Word(256n)>, cap: String, rest: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{v}:
      Bool.and(under(R.limit(cap), v), rest)

def priced(+m: Maybe<&2, Word(256n)>, +cap: String, +s: C.Side, +rest: C.Errors, +spec: Bool, ih: {empty(rest) == spec : Bool}) ->
  {empty(C.priced(m, cap, s, rest)) == valued(m, cap, spec) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+v}:
      limit(R.limit(cap), v, s, C.FiatAbove{s}, rest, spec, ih)

def timed(a: Bool, b: Bool, +q: Q.Quote, +x: Word(256n), +cap: String, +s: C.Side, +rest: C.Errors, +spec: Bool, ih: {empty(rest) == spec : Bool}) ->
  {empty(C.timed(Bool.pick(Q.Validity, a, Bool.pick(Q.Validity, b, Q.Current{}, Q.Expired{}), Q.Early{}), q, x, cap, s, rest)) ==
    Bool.and(a, Bool.and(b, valued(Q.value(q, x), cap, spec))) : Bool}:
  match a b:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      priced(Q.value(q, x), cap, s, rest, spec, ih)

def active(start: Maybe<&2, Nat>, end: Maybe<&2, Nat>, +now: Nat, ok: Bool) -> Bool:
  match start end:
    case None{} _:
      False{}
    case Some{_} None{}:
      False{}
    case Some{a} Some{b}:
      Bool.and(Nat.is_le(a, now), Bool.and(Nat.is_le(now, b), ok))

def window(+start: Maybe<&2, Nat>, +end: Maybe<&2, Nat>, +now: Nat, +q: Q.Quote, +x: Word(256n), +cap: String, +s: C.Side, +rest: C.Errors, +spec: Bool,
  ih: {empty(rest) == spec : Bool}) -> {empty(C.window(start, end, now, q, x, cap, s, rest)) == active(start, end, now, valued(Q.value(q, x), cap, spec)) : Bool}:
  match start end:
    case None{} _:
      {==}
    case Some{_} None{}:
      {==}
    case Some{+a} Some{+b}:
      timed(Nat.is_le(a, now), Nat.is_le(now, b), q, x, cap, s, rest, spec, ih)

def meets(m: Maybe<&2, Q.Quote>, id: String, currency: String, now: Nat, x: Word(256n), cap: String, rest: Bool) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Q.Quote{+asset, +code, num, den, +start, +end}}:
      +q : Q.Quote = Q.Quote{asset, code, num, den, start, end}
      Bool.and(Q.valid(q), Bool.and(String.eq(asset, id), Bool.and(String.eq(code, currency),
        active(Nat.read(start), Nat.read(end), now, valued(Q.value(q, x), cap, rest)))))

def quote(+m: Maybe<&2, Q.Quote>, +id: String, +currency: String, +now: Nat, +x: Word(256n), +cap: String, +s: C.Side, +rest: C.Errors, +spec: Bool,
  ih: {empty(rest) == spec : Bool}) -> {empty(C.quote(m, id, currency, now, x, cap, s, rest)) == meets(m, id, currency, now, x, cap, spec) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{Q.Quote{+asset, +code, +num, +den, +start, +end}}:
      +q : Q.Quote = Q.Quote{asset, code, num, den, start, end}
      +a = Nat.read(start)
      +b = Nat.read(end)
      +w = C.window(a, b, now, q, x, cap, s, rest)
      +ok = active(a, b, now, valued(Q.value(q, x), cap, spec))
      +money = String.eq(code, currency)
      +match_id = String.eq(asset, id)
      +cs = C.require(money, C.WrongCurrency{s}, w)
      +p = step(money, C.WrongCurrency{s}, w, ok, window(a, b, now, q, x, cap, s, rest, spec, ih))
      +i = step(match_id, C.WrongAsset{s}, cs, Bool.and(money, ok), p)
      step(Q.valid(q), C.Invalid{s}, C.require(match_id, C.WrongAsset{s}, cs), Bool.and(match_id, Bool.and(money, ok)), i)

def fiat(off: Bool, limits: R.Fiat, id: String, network: String, total: Word(256n), fee: Word(256n), +now: Nat, quotes: C.Quotes) -> Bool:
  match off:
    case True{}:
      True{}
    case False{}:
      R.Fiat{+code, pay, cost} = limits
      C.Quotes{p, f} = quotes
      meets(p, id, code, now, total, pay, meets(f, Q.native(network), code, now, fee, cost, True{}))

def both(off: Bool, +limits: R.Fiat, +id: String, +network: String, +total: Word(256n), +fee: Word(256n), +now: Nat, +quotes: C.Quotes) ->
  {empty(C.fiat(off, limits, id, network, total, fee, now, quotes)) == fiat(off, limits, id, network, total, fee, now, quotes) : Bool}:
  match off:
    case True{}:
      {==}
    case False{}:
      R.Fiat{+code, +pay, +cost} = limits
      C.Quotes{+p, +f} = quotes
      +name = Q.native(network)
      +rest = C.quote(f, name, code, now, fee, cost, C.Fee{}, [])
      quote(p, id, code, now, total, pay, C.Payment{}, rest, meets(f, name, code, now, fee, cost, True{}),
        quote(f, name, code, now, fee, cost, C.Fee{}, [], True{}, {==}))

law allowed_exactly:
  for +r: R.Rules
  for +id: String
  for +total: Word(256n)
  for +fee: Word(256n)
  for +now: Nat
  for +quotes: C.Quotes
  {C.allowed(r, id, total, fee, now, quotes) == Bool.and(within(R.find(r, id), total), Bool.and(under(R.amount(R.fee(r)), fee),
    fiat(C.disabled(R.fiat(r)), R.fiat(r), id, R.network(r), total, fee, now, quotes))) : Bool}

def allowed_exactly(r, id, total, fee, now, quotes):
  +limits = R.fiat(r)
  +off = C.disabled(limits)
  +network = R.network(r)
  native(r, id, total, fee, C.fiat(off, limits, id, network, total, fee, now, quotes), fiat(off, limits, id, network, total, fee, now, quotes),
    both(off, limits, id, network, total, fee, now, quotes))
