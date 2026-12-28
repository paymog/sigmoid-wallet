import Base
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

type Row is Data:
  Row{number: Nat, address: String, label: String, out: Tx.TxOut}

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
    case Row{_, _, _, out} <> tail: out <> outputs(tail)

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

def duplicate(seen: Rows, +address: String, +v: Tx.Sats, +label: String) -> Maybe<&2, Nat>:
  match seen:
    case Nil{}: None{}
    case Row{n, a, +ref, Tx.TxOut{other, _}} <> rest:
      conflict = String.eq(address, a) && Int.U64.is_eq(I.amount(v), I.amount(other)) &&
        (String.is_empty(label) || String.is_empty(ref) || String.eq(label, ref))
      Bool.pick(Unit -> Maybe<&2, Nat>, conflict, _ => Some{n}, _ => duplicate(rest, address, v, label))(Unit{})

def checked(dust: Bool, duplicate_row: Maybe<&2, Nat>, sum: Maybe<&2, Int.U64>, row: Row) -> Checked:
  match dust duplicate_row sum:
    case False{} _ _: Fail{"zero or dust amount"}
    case _ Some{n} _: Fail{"duplicate payment with row " ++ Nat.show(n)}
    case _ _ None{}: Fail{"total exceeds Bitcoin supply"}
    case True{} None{} Some{total}: Done{Next{row, total}}

def recipient(account: Maybe<&2, Account.Account>, value: Amount, +label: String, n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  match account value:
    case None{} _: Fail{"invalid address or wrong network"}
    case _ None{}: Fail{"invalid BTC decimal or amount exceeds Bitcoin supply"}
    case Some{Account.Account{_, _, +address, kind, script}} Some{+v}:
      +sats = I.amount(v)
      checked(Int.U64.is_le(P.dust(String.eq(kind, "P2TR")), sats), duplicate(seen, address, v, label), Ledger.add(sum, sats), Row{n, address, label, Tx.TxOut{v, script}})

def fields(xs: Lines, network: String, n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  match xs:
    case [address, text, +label]:
      good = Nat.is_le(String.length(label), 64n) && Rules.all(printable, label)
      Bool.pick(Unit -> Checked, good, _ => recipient(Account.inspect("btc", network, address), amount(String.split(text, '.')), label, n, seen, sum), _ => Fail{"invalid reference"})(Unit{})
    case _: Fail{"expected address,amount,reference"}

def check(+line: String, network: String, +n: Nat, seen: Rows, sum: Int.U64) -> Checked:
  ok = Nat.is_le(n, 129n) && Nat.is_le(String.length(line), 173n)
  Bool.pick(Unit -> Checked, ok, _ => fields(String.split(line, ','), network, n, seen, sum), _ => Fail{"row or batch too long"})(Unit{})

def cons(row: Row, result: Parsed) -> Parsed:
  match result:
    case Fail{error}: Fail{error}
    case Done{rows}: Done{row <> rows}

def step(result: Checked, n: Nat, next: Row -> Int.U64 -> Parsed) -> Parsed:
  match result:
    case Fail{error}: Fail{"Row " ++ Nat.show(n) ++ ": " ++ error}
    case Done{Next{+row, sum}}: cons(row, next(row, sum))

def scan(xs: Lines, +network: String, +n: Nat, +seen: Rows, sum: Int.U64) -> Parsed:
  match xs:
    case Nil{}: Done{[]}
    case line <> rest:
      step(check(line, network, n, seen, sum), n, row => total => scan(rest, network, 1n+n, row <> seen, total))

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

def start(xs: Maybe<&2, Lines>, network: String) -> Parsed:
  match xs:
    case Some{first <> rest}: scan(first <> rest, network, 2n, [], Int.U64.from_u32(0))
    case Some{Nil{}}: Fail{"Row 2: missing payment"}
    case None{}: Fail{"Row 1: expected address,amount,reference"}

def parse(text: String, network: String) -> Parsed: start(lines(text), network)
