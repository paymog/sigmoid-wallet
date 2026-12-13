import Base
import ../input.bend as Input
import ../keys.bend as Keys

def Octets() -> Data:
  List<&2, Nat>

type Field is Data:
  Field{value: Octets, rest: Octets}

def value(field: Field) -> Octets:
  Field{x, _} = field
  x

def rest(field: Field) -> Octets:
  Field{_, xs} = field
  xs

type Transfer is Data:
  Transfer{to: Octets, value: Octets, gas: Octets, tip: Octets, cap: Octets}

def body(raw: Octets) -> IO(Octets):
  match raw:
    case Con{2n, Con{248n, Con{+size, +payload}}}:
      do IO<Octets>:
        Input.check(Nat.is_ge(size, 56n) && Nat.is_eq(List.length(&2, Nat, payload), size), "Invalid EIP-1559 list length")
        return payload
    case Con{2n, Con{tag, +payload}}:
      do IO<Octets>:
        +size : Nat = List.length(&2, Nat, payload)
        Input.check(Nat.is_lt(size, 56n) && Nat.is_eq(tag, 192n+size), "Invalid EIP-1559 list length")
        return payload
    case _:
      IO.die(Octets, 1, "Expected an unsigned EIP-1559 type 2 transaction")

def head_ge(xs: Octets, n: Nat) -> Bool:
  match xs:
    case Con{b, _}:
      Nat.is_ge(b, n)
    case Nil{}:
      False{}

def integer(xs: Octets, width: Nat) -> IO(Field):
  match xs:
    case Con{128n, rest}:
      IO.pure(Field, Field{[], rest})
    case Con{129n+len, +rest}:
      do IO<Field>:
        +size : Nat = 1n+len
        Input.check(Nat.is_le(size, width), "EIP-1559 integer exceeds field width")
        +value : Octets = List.take(&2, Nat, rest, size)
        min : Nat = Bool.pick(Nat, Nat.is_eq(size, 1n), 128n, 1n)
        Input.check(Nat.is_eq(List.length(&2, Nat, value), size) && head_ge(value, min), "Noncanonical or truncated EIP-1559 integer")
        return Field{value, List.drop(&2, Nat, rest, size)}
    case Con{+b, rest}:
      do IO<Field>:
        Input.check(Nat.is_ne(b, 0n), "Noncanonical EIP-1559 zero")
        return Field{[b], rest}
    case Nil{}:
      IO.die(Field, 1, "Missing EIP-1559 integer")

def address(xs: Octets) -> IO(Field):
  match xs:
    case Con{148n, +rest}:
      do IO<Field>:
        +to : Octets = List.take(&2, Nat, rest, 20n)
        Input.check(Nat.is_eq(List.length(&2, Nat, to), 20n), "Truncated destination address")
        return Field{to, List.drop(&2, Nat, rest, 20n)}
    case _:
      IO.die(Field, 1, "Expected a 20-byte destination address")

def native_only(xs: Octets) -> IO(Unit):
  match xs:
    case Con{128n, Con{192n, Nil{}}}:
      IO.pure(Unit, Unit{})
    case _:
      IO.die(Unit, 1, "Expected empty calldata and access list for a native transfer")

def chain_is(rev: Octets, +id: Nat) -> Bool:
  match rev:
    case Nil{}:
      Nat.is_eq(id, 0n)
    case Con{b, tail}:
      Nat.is_eq(b, Nat.mod(id, 256n)) && chain_is(tail, Nat.div(id, 256n))

def ordered_lex(a: Octets, b: Octets) -> Bool:
  match a b:
    case Con{+x, xs} Con{+y, ys}:
      Nat.is_lt(x, y) || (Nat.is_eq(x, y) && ordered_lex(xs, ys))
    case _ _:
      True{}

def ordered(+a: Octets, +b: Octets) -> Bool:
  +an = List.length(&2, Nat, a)
  +bn = List.length(&2, Nat, b)
  Nat.is_lt(an, bn) || (Nat.is_eq(an, bn) && ordered_lex(a, b))

def decode(payload: Octets, chain: Nat) -> IO(Transfer):
  do IO<Transfer>:
    +chain_field : Field <- integer(payload, 32n)
    Input.check(chain_is(List.reverse(&2, Nat, value(chain_field)), chain), "Transaction chain ID does not match the network")
    +nonce_field : Field <- integer(rest(chain_field), 8n)
    Input.check(ordered(value(nonce_field), [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]), "Nonce exceeds EIP-2681 limit")
    +tip_field : Field <- integer(rest(nonce_field), 32n)
    +cap_field : Field <- integer(rest(tip_field), 32n)
    +tip : Octets = value(tip_field)
    +cap : Octets = value(cap_field)
    Input.check(ordered(tip, cap), "Priority fee exceeds max fee")
    +gas_field : Field <- integer(rest(cap_field), 8n)
    +gas : Octets = value(gas_field)
    Input.check(ordered([82n, 8n], gas), "Gas limit is below intrinsic cost")
    +to_field : Field <- address(rest(gas_field))
    +value_field : Field <- integer(rest(to_field), 32n)
    native_only(rest(value_field))
    return Transfer{value(to_field), value(value_field), gas, tip, cap}

# Convert exact amounts to decimal without storing a 256-bit value in Nat.
def carry_digits(fuel: Nat, +carry: Nat) -> Octets:
  match fuel carry:
    case 1n+f 1n+_:
      Nat.mod(carry, 10n) <> carry_digits(f, Nat.div(carry, 10n))
    case _ _:
      []

def multiply_digits(digits: Octets, carry: Nat) -> Octets:
  match digits:
    case Con{d, rest}:
      +x = (d * 256n + carry : Nat)
      Nat.mod(x, 10n) <> multiply_digits(rest, Nat.div(x, 10n))
    case Nil{}:
      carry_digits(3n, carry)

def decimal_digits(xs: Octets, digits: Octets) -> Octets:
  match xs:
    case Con{b, rest}:
      decimal_digits(rest, multiply_digits(digits, b))
    case Nil{}:
      digits

def decimal_string(digits: Octets, acc: String) -> String:
  match digits:
    case Con{d, rest}:
      decimal_string(rest, SCon{Chr{U32.from_nat(48n+d)}, acc})
    case Nil{}:
      acc

def decimal(xs: Octets) -> String:
  decimal_string(decimal_digits(xs, [0n]), "")

def review(t: Transfer, symbol: String) -> IO(Unit):
  Transfer{to, value, gas, tip, cap} = t
  do IO<Unit>:
    IO.print_err("Destination: 0x" ++ Keys.hex(to))
    IO.print_err("Amount (" ++ symbol ++ "): " ++ decimal(value) ++ " wei")
    IO.print_err("Gas limit: " ++ decimal(gas))
    IO.print_err("Max priority fee: " ++ decimal(tip) ++ " wei/gas")
    IO.print_err("Max fee: " ++ decimal(cap) ++ " wei/gas")

def list_packet(short: Bool, size: Nat, payload: Octets) -> Octets:
  match short:
    case True{}:
      2n <> Nat.add(192n, size) <> payload
    case False{}:
      2n <> 248n <> size <> payload

# These field limits bound even the signed list payload below 256 bytes.
def packet(+payload: Octets) -> Octets:
  +size = List.length(&2, Nat, payload)
  list_packet(Nat.is_lt(size, 56n), size, payload)

def trim_zero(+xs: Octets) -> Octets:
  match xs:
    case Con{0n, tail}:
      trim_zero(tail)
    case _:
      xs

def scalar(+xs: Octets) -> Octets:
  match xs:
    case Con{b, Nil{}}:
      Bool.pick(Octets, Nat.is_lt(b, 128n), xs, 129n <> xs)
    case _:
      Nat.add(128n, List.length(&2, Nat, xs)) <> xs

def signature(parity: Octets, r: Octets, s: Octets) -> IO(Octets):
  match parity:
    case Con{0n, Nil{}}:
      IO.pure(Octets, 128n <> List.append(&2, Nat, scalar(trim_zero(r)), scalar(trim_zero(s))))
    case Con{1n, Nil{}}:
      IO.pure(Octets, 1n <> List.append(&2, Nat, scalar(trim_zero(r)), scalar(trim_zero(s))))
    case _:
      IO.die(Octets, 1, "Invalid recoverable signature")

def signed(payload: Octets, +rs: Octets) -> IO(Unit):
  do IO<Unit>:
    +tail : Octets = List.drop(&2, Nat, rs, 32n)
    sig : Octets <- signature(List.drop(&2, Nat, tail, 32n), List.take(&2, Nat, rs, 32n), List.take(&2, Nat, tail, 32n))
    IO.print("0x" ++ Keys.hex(packet(List.append(&2, Nat, payload, sig))))

def sign(key: List<&2, Nat>, chain: Nat, symbol: String, +text: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(String.take(text, 2n), "0x"), "Expected 0x-prefixed transaction hex")
    Input.check(Nat.is_le(String.length(text), 354n), "EIP-1559 transaction exceeds native transfer size limit")
    +raw : Octets <- Keys.unhex(String.drop(text, 2n))
    +payload : Octets <- body(raw)
    t : Transfer <- decode(payload, chain)
    review(t, symbol)
    digest : Octets <- Keys.keccak(raw)
    rs : Octets <- Keys.recoverable(key, digest)
    signed(payload, rs)
