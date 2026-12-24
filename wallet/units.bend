import Base
import ../hype/amount.bend as Amount
import ../amount.bend as Decimal
import ../amount-word.bend as A
import ../evm/wire.bend as Wire
import ../input.bend as Input
import ./evm-domain.bend as Domain
import bend-kit-int@0.2.0.0/int.bend as Int

def scaled(+places: Nat, +whole: String, +fraction: String) -> Maybe<&2, String>:
  +n = String.length(fraction)
  ok = Bool.not(String.is_empty(whole)) && Amount.digits(whole) && Amount.digits(fraction)
  Bool.pick(Maybe<&2, String>, Nat.is_le(n, places) && ok, Some{Decimal.trim(whole ++ fraction ++ String.repeat("0", Nat.sub(places, n)))}, None{})

def parse(places: Nat, parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case [whole]: scaled(places, whole, "")
    case [whole, SCon{c, rest}]: scaled(places, whole, SCon{c, rest})
    case _: None{}

def encode(kind: String, text: String) -> IO(String):
  match kind:
    case "evm":
      do IO<String>:
        n : Word(256n) <- Input.require(Word(256n), Int.Int.read(256n, False{}, 10, text), "Amount exceeds 256 bits")
        return Domain.quantity(Wire.trim_zero(A.octets(32n, n, [])))
    case "sol":
      do IO<String>:
        n : Int.U64 <- Input.require(Int.U64, Int.U64.read(text), "Amount exceeds 64 bits")
        return Int.U64.show(n)
    case _: IO.die(String, 2, "Expected evm or sol")

def run(args: List<String>) -> IO(Unit):
  match args:
    case [kind, +scale, +value]:
      do IO<Unit>:
        Input.check(Nat.is_le(String.length(value), 335n) && Nat.is_le(String.length(scale), 3n), "Amount or precision too long")
        +places : Nat <- Input.require(Nat, Nat.read(scale), "Invalid precision")
        Input.check(Nat.is_le(places, 255n), "Invalid precision")
        text : String <- Input.require(String, parse(places, String.split(value, '.')), "Enter a decimal amount with at most " ++ Nat.show(places) ++ " fractional digits.")
        result : String <- encode(kind, text)
        IO.print(result)
    case _: IO.die(Unit, 2, "Expected units (evm | sol) DECIMALS AMOUNT")
