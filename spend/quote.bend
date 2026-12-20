import Base
import ./rules.bend as R
import ../amount-ratio.bend as Ratio

type Quote is Data:
  Quote{asset: String, currency: String, num: String, den: String, start: String, end: String}

def asset(q: Quote) -> String:
  Quote{id, _, _, _, _, _} = q
  id

def native(+net: String) -> String:
  Bool.pick(String, String.starts_with(net, "btc:"), net, net ++ ":native")

def identified(+parts: List<&2, String>) -> Bool:
  match parts:
    case +family <> +net <> +rest:
      R.asset_id(family <> net <> rest, family ++ ":" ++ net)
    case _:
      False{}

def ordered(start: Maybe<&2, Nat>, end: Maybe<&2, Nat>) -> Bool:
  match start end:
    case Some{a} Some{b}:
      Nat.is_le(a, b)
    case _ _:
      False{}

def checks(q: Quote) -> Bool:
  Quote{+id, +currency, +num, +den, +start, +end} = q
  (identified(String.split(id, ':')) || String.eq(id, "hype:mainnet:native") || String.eq(id, "hype:testnet:native")) &&
    Nat.is_eq(String.length(currency), 3n) && R.all(Char.is_upper, currency) &&
    R.uint(num) && R.uint(den) && Bool.not(String.eq(num, "0")) && Bool.not(String.eq(den, "0")) &&
    R.uint(start) && R.uint(end) && ordered(Nat.read(start), Nat.read(end))

def lines(q: Quote) -> List<&2, String>:
  Quote{id, currency, num, den, start, end} = q
  ["version 1", "asset " ++ id, "currency " ++ currency, "numerator " ++ num, "denominator " ++ den, "valid-from " ++ start, "valid-until " ++ end, ""]

def valid(+q: Quote) -> Bool:
  Bool.and(R.safe(lines(q)), checks(q))

def show(q: Quote) -> String:
  String.join(lines(q), "\n")

def decode(xs: List<&2, String>) -> Maybe<&2, Quote>:
  match xs:
    case [_, id, currency, num, den, start, end, _]:
      Some{Quote{R.drop(6n, id), R.drop(9n, currency), R.drop(10n, num), R.drop(12n, den), R.drop(11n, start), R.drop(12n, end)}}
    case _:
      None{}

def accept(ok: Bool, q: Quote) -> Maybe<&2, Quote>:
  match ok:
    case True{}:
      Some{q}
    case False{}:
      None{}

def verify(m: Maybe<&2, Quote>, text: String) -> Maybe<&2, Quote>:
  match m:
    case None{}:
      None{}
    case Some{+q}:
      accept(Bool.and(valid(q), String.eq(show(q), text)), q)

def parse(+text: String) -> Maybe<&2, Quote>:
  verify(decode(String.lines(text)), text)

type Validity is Data:
  Current{}
  Early{}
  Expired{}

def window(+start: Nat, end: Nat, +now: Nat) -> Validity:
  Bool.pick(Validity, Nat.is_le(start, now), Bool.pick(Validity, Nat.is_le(now, end), Current{}, Expired{}), Early{})

def ratio(num: Maybe<&2, Word(256n)>, den: Maybe<&2, Word(256n)>, amount: Word(256n)) -> Maybe<&2, Word(256n)>:
  match num den:
    case Some{a} Some{b}:
      Ratio.convert(256n, amount, a, b)
    case _ _:
      None{}

def value(q: Quote, amount: Word(256n)) -> Maybe<&2, Word(256n)>:
  Quote{_, _, num, den, _, _} = q
  ratio(R.limit(num), R.limit(den), amount)
