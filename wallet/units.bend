import Base
import ./scale.bend as Scale
import ../amount-word.bend as A
import ../evm/wire.bend as Wire
import ../input.bend as Input
import ./evm-domain.bend as Domain
import bend-kit-int@0.2.0.0/int.bend as Int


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
        text : String <- Input.require(String, Scale.parse(places, String.split(value, '.')), "Enter a decimal amount with at most " ++ Nat.show(places) ++ " fractional digits.")
        result : String <- encode(kind, text)
        IO.print(result)
    case _: IO.die(Unit, 2, "Expected units (evm | sol) DECIMALS AMOUNT")
