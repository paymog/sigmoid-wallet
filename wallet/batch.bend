import Base
import ./scale.bend as Scale
import ../sol/build.bend as B
import ../sol/message.bend as M
import ./account.bend as Account
import ./payment.bend as P
import ./ledger.bend as Ledger
import ../bitcoin/tx.bend as Tx
import ../bitcoin/address.bend as Addr
import ../btc/intent.bend as I
import ../amount.bend as A
import ../amount-word.bend as W
import ../spend/rules.bend as Rules
import bend-kit-int@0.2.0.0/int.bend as Int

type Asset is Data:
  Bitcoin{}
  Solana{}

type Entry<-V: Data> is Data:
  Row{number: Nat, address: String, label: String, value: V, payload: List<&2, Nat>}

def Row() -> Data: Entry<Int.U64>

def Rows() -> Data: List<&2, Row>
def Lines() -> Data: List<&2, String>
def Parsed() -> Data: Result<&2, &2, String, Rows>
def Amount() -> Data: Maybe<&2, Tx.Sats>
type Next is Data:
  Next{row: Row, sum: Int.U64}

def Checked() -> Data: Result<&2, &2, String, Next>

def outputs(rows: Rows) -> List<&2, Tx.TxOut>:
  match rows:
    case Nil{}: []
    case Row{_, _, _, value, script} <> tail: Tx.TxOut{P.halves(value), script} <> outputs(tail)

def transfers(rows: Rows) -> B.Rows:
  match rows:
    case Nil{}: []
    case Row{_, _, _, value, key} <> tail: M.Transfer{key, B.little(value)} <> transfers(tail)

def Bytes() -> Data: List<&2, Nat>

def matches(rows: Rows, extra: Bytes, tx: Tx.Tx) -> Bool:
  Tx.Tx{_, _, outs, _} = tx
  Addr.same(Tx.outs(outs), Tx.cat(Tx.outs(outputs(rows)), extra))

def exact(ok: Bool, v: Tx.Sats) -> Amount:
  match ok:
    case True{}: Some{v}
    case False{}: None{}

def verify(raw: String, candidate: Amount) -> Amount:
  match candidate:
    case None{}: None{}
    case Some{+v}: exact(String.eq(A.trim(raw), W.show(I.amount(v))), v)

def halves(ok: Bool, value: Maybe<&2, Int.U64>) -> Amount:
  match ok value:
    case True{} Some{n}: Some{P.halves(n)}
    case _ _: None{}

def decimal(+whole: String, +fraction: String) -> Amount:
  ok = Rules.decimal_text(whole) && Rules.all(Char.is_digit, fraction)
  verify(whole ++ String.take(fraction ++ "00000000", 8n), halves(ok, P.decimal(whole, fraction)))

def amount(parts: Lines) -> Amount:
  match parts:
    case [whole]: decimal(whole, "0")
    case [whole, fraction]: decimal(whole, fraction)
    case _: None{}

def printable(c: Char) -> Bool:
  Chr{+n} = c
  U32.is_le(32, n) && U32.is_le(n, 126) && Bool.not(U32.is_eq(n, 34))

def reference(+label: String) -> Bool:
  Nat.is_le(String.length(label), 64n) && Rules.all(printable, label)

def repeated(~V: Data, ~eq: V -> V -> Bool, seen: List<&2, Entry<V>>, +address: String, +v: V, +label: String) -> Maybe<&2, Nat>:
  match seen:
    case Nil{}: None{}
    case Row{n, a, +ref, other, _} <> rest:
      conflict = String.eq(address, a) && eq(v, other) &&
        (String.is_empty(label) || String.is_empty(ref) || String.eq(label, ref))
      Bool.pick(Unit -> Maybe<&2, Nat>, conflict, _ => Some{n}, _ => repeated(~V, ~eq, rest, address, v, label))(Unit{})

def duplicate(seen: Rows, address: String, v: Int.U64, label: String) -> Maybe<&2, Nat>:
  repeated(~Int.U64, ~Int.U64.is_eq, seen, address, v, label)

def checked(dust: Bool, duplicate_row: Maybe<&2, Nat>, sum: Maybe<&2, Int.U64>, row: Row, overflow: String) -> Checked:
  match dust duplicate_row sum:
    case False{} _ _: Fail{"zero or dust amount"}
    case _ Some{n} _: Fail{"duplicate payment with row " ++ Nat.show(n)}
    case _ _ None{}: Fail{overflow}
    case True{} None{} Some{total}: Done{Next{row, total}}

def recipient(account: Maybe<&2, Account.Account>, value: Amount, +label: String, n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  match account value:
    case None{} _: Fail{"invalid address or wrong network"}
    case _ None{}: Fail{"invalid BTC decimal or amount exceeds Bitcoin supply"}
    case Some{Account.Account{_, _, +address, kind, script}} Some{+v}:
      +sats = I.amount(v)
      checked(Int.U64.is_le(P.dust(String.eq(kind, "P2TR")), sats), duplicate(seen, address, sats, label), Ledger.add(sum, sats), Row{n, address, label, sats, script}, "total exceeds Bitcoin supply")

def units(+bytes: Nat, canonical: Bool, text: Maybe<&2, String>) -> Maybe<&2, Word(W.width(bytes))>:
  match text:
    case None{}: None{}
    case Some{+s}:
      do Maybe<&2, Word(W.width(bytes))>:
        +n : Word(W.width(bytes)) <- Int.Int.read(W.width(bytes), False{}, 10, s)
        ok : Bool = canonical && Bool.not(Int.Int.is_zero(W.width(bytes), n)) && String.eq(A.decimal(W.octets(bytes, n, [])), s)
        Bool.pick(Maybe<&2, Word(W.width(bytes))>, ok, Some{n}, None{})

def scaled(+bytes: Nat, places: Nat, +parts: Lines) -> Maybe<&2, Word(W.width(bytes))>:
  match parts:
    case +whole <> _: units(bytes, Rules.decimal_text(whole), Scale.parse(places, parts))
    case Nil{}: None{}

def lamports(parts: Lines) -> Maybe<&2, Int.U64>:
  Maybe.map(&2, Word(64n), Int.U64, w => Int.U64{w}, scaled(8n, 9n, parts))

def plus(a: Int.U64, b: Int.U64) -> Maybe<&2, Int.U64>:
  match a b:
    case Int.U64{x} Int.U64{y}: Maybe.map(&2, Word(64n), Int.U64, w => Int.U64{w}, B.add(x, Some{y}))

def solana(account: Maybe<&2, Account.Account>, value: Maybe<&2, Int.U64>, +label: String, n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  match account value:
    case None{} _: Fail{"invalid Solana address"}
    case _ None{}: Fail{"invalid SOL decimal, zero amount or amount exceeds 64 bits"}
    case Some{Account.Account{_, _, +address, _, key}} Some{+v}:
      checked(True{}, duplicate(seen, address, v, label), plus(sum, v), Row{n, address, label, v, key}, "total exceeds 64 bits")

def payment(asset: Asset, network: String, address: String, text: String, label: String, n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  match asset:
    case Bitcoin{}: recipient(Account.inspect("btc", network, address), amount(String.split(text, '.')), label, n, seen, sum)
    case Solana{}: solana(Account.inspect("sol", network, address), lamports(String.split(text, '.')), label, n, seen, sum)

def fields(xs: Lines, asset: Asset, network: String, n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  match xs:
    case [address, text, +label]:
      good = reference(label)
      Bool.pick(Unit -> Checked, good, _ => payment(asset, network, address, text, label, n, seen, sum), _ => Fail{"invalid reference"})(Unit{})
    case _: Fail{"expected address,amount,reference"}

def check(+line: String, asset: Asset, network: String, +n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  ok = Nat.is_le(n, 129n) && Nat.is_le(String.length(line), 173n)
  Bool.pick(Unit -> Checked, ok, _ => fields(String.split(line, ','), asset, network, n, seen, sum), _ => Fail{"row or batch too long"})(Unit{})

def cons(row: Row, result: Parsed) -> Parsed:
  match result:
    case Fail{error}: Fail{error}
    case Done{rows}: Done{row <> rows}

def step(result: Checked, n: Nat, next: Row -> Int.U64 -> Parsed) -> Parsed:
  match result:
    case Fail{error}: Fail{"Row " ++ Nat.show(n) ++ ": " ++ error}
    case Done{Next{+row, sum}}: cons(row, next(row, sum))

def scan(xs: Lines, +asset: Asset, +network: String, +n: Nat, +seen: Rows, sum: Int.U64) -> Parsed:
  match xs:
    case Nil{}: Done{[]}
    case line <> rest:
      step(check(line, asset, network, n, seen, sum), n, row => total => scan(rest, asset, network, 1n+n, row <> seen, total))

def crlf(line: String, parts: Lines) -> String:
  match parts:
    case [s, ""]: s
    case _: line

def normalize(xs: Lines) -> Lines:
  match xs:
    case Nil{}: []
    case [""]: []
    case [last]: [last]
    case +line <> rest: crlf(line, String.split(line, '\r')) <> normalize(rest)

def header(xs: Lines) -> Maybe<&2, Lines>:
  match xs:
    case "address,amount,reference" <> rest: Some{rest}
    case _: None{}

def lines(text: String) -> Maybe<&2, Lines>: header(normalize(String.lines(text)))

def start(xs: Maybe<&2, Lines>, asset: Asset, network: String) -> Parsed:
  match xs:
    case Some{first <> rest}: scan(first <> rest, asset, network, 2n, [], Int.U64.from_u32(0))
    case Some{Nil{}}: Fail{"Row 2: missing payment"}
    case None{}: Fail{"Row 1: expected address,amount,reference"}

def parse(text: String, asset: Asset, network: String) -> Parsed: start(lines(text), asset, network)
