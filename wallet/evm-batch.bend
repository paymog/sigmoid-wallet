import Base
import ./batch.bend as C
import ./evm-budget.bend as B
import ../amount-word.bend as A
import ../decoding.bend as D
import ../evm/intent.bend as I
import ../evm/wire.bend as Wire
import bend-kit-int@0.2.0.0/int.bend as Int

def Row() -> Data: C.Entry<I.Octets>
def Rows() -> Data: List<&2, Row>
def Parsed() -> Data: I.Parse(Rows)

def wei(parts: C.Lines) -> Maybe<&2, I.Octets>:
  Maybe.map(&2, Word(256n), I.Octets, w => Wire.trim_zero(A.octets(32n, w, [])), C.scaled(32n, 18n, parts))

def unique(duplicate: Maybe<&2, Nat>, row: Row) -> I.Parse(Row):
  match duplicate:
    case Some{n}: Fail{"duplicate payment with row " ++ Nat.show(n)}
    case None{}: Done{row}

def payment(address: Maybe<&2, I.Octets>, value: Maybe<&2, I.Octets>, +label: String, n: Nat, seen: Rows) -> I.Parse(Row):
  match address value:
    case None{} _: Fail{"invalid address"}
    case _ None{}: Fail{"expected a positive amount up to 256 bits with at most 18 decimal places"}
    case Some{+to} Some{+v}:
      +a = "0x" ++ D.hex_encode(to)
      unique(C.repeated(~I.Octets, ~I.equal_bytes, seen, a, v, label), C.Row{n, a, label, v, to})

def fields(xs: C.Lines, n: Nat, seen: Rows) -> I.Parse(Row):
  match xs:
    case [+address, text, +label]:
      do Result<&2, &2, String, Row>:
        _ : Unit <- I.check(C.reference(label), "invalid reference")
        _ : Unit <- I.check(String.starts_with(address, "0x") && Nat.is_eq(String.length(address), 42n), "invalid address")
        payment(D.hex(String.drop(address, 2n)), wei(String.split(text, '.')), label, n, seen)
    case _: Fail{"expected address,amount,reference"}

def step(result: I.Parse(Row), n: Nat, next: Row -> Parsed) -> Parsed:
  match result:
    case Fail{error}: Fail{"Row " ++ Nat.show(n) ++ ": " ++ error}
    case Done{+row}:
      do Result<&2, &2, String, Rows>:
        tail : Rows <- next(row)
        return row <> tail

def scan(xs: C.Lines, +n: Nat, +seen: Rows) -> Parsed:
  match xs:
    case Nil{}: Done{[]}
    case +line <> rest:
      ok = Nat.is_le(n, 129n) && Nat.is_le(String.length(line), 187n)
      step(Bool.pick(Unit -> I.Parse(Row), ok, _ => fields(String.split(line, ','), n, seen), _ => Fail{"row or batch too long"})(Unit{}), n, row => scan(rest, 1n+n, row <> seen))

def parse(xs: Maybe<&2, C.Lines>) -> Parsed:
  match xs:
    case Some{first <> rest}: scan(first <> rest, 2n, [])
    case Some{Nil{}}: Fail{"Row 2: missing payment"}
    case None{}: Fail{"Row 1: expected address,amount,reference"}

type Item is Data:
  Item{row: Row, nonce: Int.U64}

def Items() -> Data: List<&2, Item>
def Plans() -> Data: Maybe<&2, Items>

def prepend(free: Bool, item: Item, rest: Plans) -> Plans:
  match free rest:
    case True{} Some{xs}: Some{item <> xs}
    case _ _: None{}

def next(n: Int.U64) -> Int.U64: Int.U64.add(Int.U64.from_u32(1), n)

def assign(rows: Rows, +first: Int.U64, +stop: Int.U64) -> Plans:
  match rows:
    case Nil{}: Some{[]}
    case row <> rest:
      prepend(Int.U64.is_lt(first, stop), Item{row, first}, assign(rest, next(first), stop))

def name(id: String, row: Nat) -> String: id ++ "-" ++ Nat.show(Nat.sub(row, 1n))

type Charge is Data:
  Charge{value: I.Octets, gas: Nat}

def Charges() -> Data: List<&2, Charge>

def gas(items: Charges) -> Nat:
  match items:
    case Nil{}: 0n
    case Charge{_, g} <> tail: Nat.add(g, gas(tail))

# Keep whole column sums, including overflow, until the budget check carries them.
def plus(n: Nat, +a: I.Octets, +b: I.Octets) -> I.Octets:
  match n:
    case 0n: []
    case 1n+k: Nat.add(B.digit(a), B.digit(b)) <> plus(k, B.rest(a), B.rest(b))

def columns(items: Charges, +width: Nat) -> I.Octets:
  match items:
    case Nil{}: []
    case Charge{value, _} <> rest: plus(width, List.reverse(&2, Nat, value), columns(rest, width))

def affordable(+items: Charges, price: I.Octets, balance: I.Octets, cap: I.Octets, +width: Nat) -> Bool:
  +units = gas(items)
  +p = List.reverse(&2, Nat, price)
  B.fits(width, units, p, columns(items, width), List.reverse(&2, Nat, balance), 0n) &&
    B.fits(width, units, p, [], List.reverse(&2, Nat, cap), 0n)
