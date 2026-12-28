import Base
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-base58@0.1.0.1/base58.bend as Base58

# Keep full-width base units as decimal digits. Base Nat.read stops at 48 bits.
type Units is Data:
  Units{digits: String}

type Recipients is Data:
  Recipients{csv: String}

type Action is Data:
  Transfer{}

type Asset is Data:
  Asset{id: String, action: Action, recipients: Recipients, payment: Units, daily: Units, second: String}

type Fiat is Data:
  Fiat{currency: String, payment: String, fee: String}

type Rules is Data:
  Rules{network: String, signer: String, fee: Units, fiat: Fiat, approver: String, assets: List<&2, Asset>}

def signer(r: Rules) -> String:
  Rules{_, id, _, _, _, _} = r
  id

def network(r: Rules) -> String:
  Rules{net, _, _, _, _, _} = r
  net

def fee(r: Rules) -> Units:
  Rules{_, _, cap, _, _, _} = r
  cap

def fiat(r: Rules) -> Fiat:
  Rules{_, _, _, limits, _, _} = r
  limits

def approver(r: Rules) -> Maybe<&2, String>:
  Rules{_, _, _, _, +key, _} = r
  Bool.pick(Maybe<&2, String>, String.eq(key, "-"), None{}, Some{key})

def assets(r: Rules) -> List<&2, Asset>:
  Rules{_, _, _, _, _, xs} = r
  xs

def asset_name(a: Asset) -> String:
  Asset{id, _, _, _, _, _} = a
  id

def find_in(xs: List<&2, Asset>, +id: String) -> Maybe<&2, Asset>:
  match xs:
    case Nil{}:
      None{}
    case +a <> rest:
      Bool.pick(Unit -> Maybe<&2, Asset>, String.eq(asset_name(a), id), _ => Some{a}, _ => find_in(rest, id))(Unit{})

def find(r: Rules, id: String) -> Maybe<&2, Asset>:
  find_in(assets(r), id)

def permits(rs: Recipients, id: String) -> Bool:
  Recipients{+csv} = rs
  String.eq(csv, "any") || List.contains(~String, ~String.eq, String.split(csv, ','), id)

def all(~test: Char -> Bool, s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{+c, rest}:
      Bool.and(test(c), all(~test, rest))

def identity(+s: String) -> Bool:
  Bool.not(String.is_empty(s)) && all(+c => Char.is_alpha(c) || Char.is_digit(c), s)

def hex(+s: String, n: Nat) -> Bool:
  Nat.is_eq(String.length(s), n) && all(+c => Char.is_digit(c) || String.contains("abcdef", SCon{c, ""}), s)

def decimal_text(+s: String) -> Bool:
  Bool.not(String.is_empty(s)) && (String.eq(s, "0") || Bool.not(String.starts_with(s, "0"))) && all(Char.is_digit, s)

def read_units(ok: Bool, s: String) -> Maybe<&2, Word(256n)>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Int.Int.read(256n, False{}, 10, s)

def limit(+s: String) -> Maybe<&2, Word(256n)>:
  read_units(Bool.and(decimal_text(s), Nat.is_le(String.length(s), 256n)), s)

def uint(s: String) -> Bool:
  Maybe.is_some(&2, Word(256n), limit(s))

def amount(u: Units) -> Maybe<&2, Word(256n)>:
  Units{s} = u
  limit(s)

def decoded_mint(m: Maybe<&2, String>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{bytes}:
      Nat.is_eq(String.length(bytes), 32n)

def mint(+s: String) -> Bool:
  +n = String.length(s)
  Nat.is_le(32n, n) && Nat.is_le(n, 44n) && decoded_mint(Base58.decode(s))

def evm(+family: String, +network: String) -> Bool:
  (String.eq(family, "evm") && uint(network) && Bool.not(String.eq(network, "0"))) ||
    (String.eq(family, "base") && (String.eq(network, "8453") || String.eq(network, "84532")))

def asset_id(parts: List<&2, String>, +net: String) -> Bool:
  match parts:
    case [+family, +network]:
      String.eq(family, "btc") && String.eq(net, family ++ ":" ++ network) && (String.eq(network, "mainnet") || String.eq(network, "signet") || String.eq(network, "regtest"))
    case [+family, +network, kind]:
      String.eq(net, family ++ ":" ++ network) && String.eq(kind, "native") && ((evm(family, network)) ||
        (String.eq(family, "sol") && (String.eq(network, "mainnet") || String.eq(network, "devnet"))))
    case [+family, +network, +kind, +id]:
      String.eq(net, family ++ ":" ++ network) && ((evm(family, network) && String.eq(kind, "erc20") && hex(id, 40n)) ||
        (String.eq(family, "sol") && (String.eq(network, "mainnet") || String.eq(network, "devnet")) && String.eq(kind, "spl") && mint(id)) ||
        (String.eq(family, "hype") && (String.eq(network, "mainnet") || String.eq(network, "testnet")) && String.eq(kind, "spot") && hex(id, 32n)))
    case _:
      False{}

def ordered(xs: List<&2, String>, prev: String) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case +x <> rest:
      String.is_lt(prev, x) && identity(x) && Bool.not(String.eq(x, "any")) && ordered(rest, x)

def assets_ok(xs: List<&2, Asset>, prev: String, +net: String, +key: Bool) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Asset{+id, Transfer{}, Recipients{+csv}, Units{payment}, Units{daily}, +second} <> rest:
      String.is_lt(prev, id) && asset_id(String.split(id, ':'), net) && (String.eq(csv, "any") || ordered(String.split(csv, ','), "")) &&
        uint(payment) && uint(daily) && (String.eq(second, "-") || (key && uint(second))) && assets_ok(rest, id, net, key)

def fiat_ok(f: Fiat) -> Bool:
  Fiat{+currency, +payment, +fee} = f
  (String.eq(currency, "-") && String.eq(payment, "-") && String.eq(fee, "-")) ||
    (Nat.is_eq(String.length(currency), 3n) && all(Char.is_upper, currency) && uint(payment) && uint(fee))

def checks(r: Rules) -> Bool:
  Rules{net, id, Units{fee}, fiat, +key, +assets} = r
  identity(id) && uint(fee) && fiat_ok(fiat) && (String.eq(key, "-") || hex(key, 64n)) &&
    Bool.not(List.is_empty(&2, Asset, assets)) && assets_ok(assets, "", net, Bool.not(String.eq(key, "-")))

def asset_lines(xs: List<&2, Asset>) -> List<&2, String>:
  match xs:
    case Nil{}:
      [""]
    case Asset{id, Transfer{}, Recipients{csv}, Units{payment}, Units{daily}, second} <> rest:
      ("asset " ++ id) <> "action transfer" <> ("recipients " ++ csv) <> ("payment " ++ payment) <> ("daily " ++ daily) <> ("second " ++ second) <> asset_lines(rest)

def lines(r: Rules) -> List<&2, String>:
  Rules{net, id, Units{fee}, Fiat{currency, pay, cost}, key, assets} = r
  "version 1" <> ("network " ++ net) <> ("signer " ++ id) <> ("fee " ++ fee) <> ("currency " ++ currency) <> ("fiat-payment " ++ pay) <> ("fiat-fee " ++ cost) <> ("approver " ++ key) <> asset_lines(assets)

def clean(s: String) -> Bool:
  all(c => Bool.not(Char.is_eq(c, '\n')), s)

def safe(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> rest:
      Bool.and(clean(x), safe(rest))

def valid(+r: Rules) -> Bool:
  Bool.and(safe(lines(r)), checks(r))

def show(r: Rules) -> String:
  String.join(lines(r), "\n")

def drop(n: Nat, s: String) -> String:
  match n:
    case 0n:
      s
    case 1n+p:
      match s:
        case SNil{}:
          ""
        case SCon{_, rest}:
          drop(p, rest)

def prepend(a: Asset, xs: Maybe<&2, List<&2, Asset>>) -> Maybe<&2, List<&2, Asset>>:
  match xs:
    case None{}:
      None{}
    case Some{rest}:
      Some{a <> rest}

# The final comparison with show checks every key, constant, delimiter and action.
def decode_assets(xs: List<&2, String>) -> Maybe<&2, List<&2, Asset>>:
  match xs:
    case [_]:
      Some{[]}
    case id <> _ <> csv <> payment <> daily <> second <> rest:
      prepend(Asset{drop(6n, id), Transfer{}, Recipients{drop(11n, csv)}, Units{drop(8n, payment)}, Units{drop(6n, daily)}, drop(7n, second)}, decode_assets(rest))
    case _:
      None{}

def assemble(net: String, id: String, fee: Units, fiat: Fiat, key: String, xs: Maybe<&2, List<&2, Asset>>) -> Maybe<&2, Rules>:
  match xs:
    case None{}:
      None{}
    case Some{assets}:
      Some{Rules{net, id, fee, fiat, key, assets}}

def decode(xs: List<&2, String>) -> Maybe<&2, Rules>:
  match xs:
    case _ <> net <> id <> fee <> currency <> pay <> cost <> key <> rest:
      assemble(drop(8n, net), drop(7n, id), Units{drop(4n, fee)}, Fiat{drop(9n, currency), drop(13n, pay), drop(9n, cost)}, drop(9n, key), decode_assets(rest))
    case _:
      None{}

def accept(ok: Bool, r: Rules) -> Maybe<&2, Rules>:
  match ok:
    case True{}:
      Some{r}
    case False{}:
      None{}

def verify(m: Maybe<&2, Rules>, text: String) -> Maybe<&2, Rules>:
  match m:
    case None{}:
      None{}
    case Some{+r}:
      accept(Bool.and(valid(r), String.eq(show(r), text)), r)

def parse(+text: String) -> Maybe<&2, Rules>:
  verify(decode(String.lines(text)), text)
