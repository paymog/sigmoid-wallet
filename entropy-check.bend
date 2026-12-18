import Base
import ./keys.bend as Keys
import ./source.bend as Source
import ./bitcoin/bitcoin.bend as Btc
import ./bitcoin/tx.bend as Tx
import ./input.bend as Input
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def packed(bytes: Bytes.Bytes) -> Result<&1, &1, U32 & String, U32 & Array<U32>>:
  Bytes.Bytes{n, words} = bytes
  Done{(n, words)}

def fixture(hex: String) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
    xs : List<&2, Nat> <- Keys.unhex(hex)
    return packed(Tx.to_bytes(xs))

def vector(strength: Keys.Strength, hex: String, expected: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- fixture(hex)
    phrase : String <- IO.try(String, Keys.generated(strength, r))
    Input.check(String.eq(phrase, expected), "BIP39 vector mismatch")

def refused(result: Result<&1, &1, U32 & String, String>) -> IO(Unit):
  match result:
    case Fail{_}:
      IO.pure(Unit, Unit{})
    case Done{_}:
      IO.die(Unit, 1, "Unexpected mnemonic")

def smoke(+strength: Keys.Strength) -> IO(Unit):
  do IO<Unit>:
    phrase : String <- Keys.generate(strength)
    decoded : Maybe<&2, List<&2, Nat>> <- Btc.mnemonic.check(phrase)
    xs : List<&2, Nat> <- Input.require(List<&2, Nat>, decoded, "Invalid generated mnemonic")
    Input.check(Nat.is_eq(Tx.len(xs), U32.to_nat(Keys.size(strength))), "Wrong strength")

def main() -> IO(Unit):
  do IO<Unit>:
    vector(Keys.Words12{}, "00000000000000000000000000000000", "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about")
    vector(Keys.Words24{}, "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo vote")
    short : Result<&1, &1, U32 & String, U32 & Array<U32>> <- fixture("00000000000000000000000000000000")
    a : Result<&1, &1, U32 & String, String> <- Keys.generated(Keys.Words24{}, short)
    refused(a)
    b : Result<&1, &1, U32 & String, String> <- Keys.generated(Keys.Words12{}, Fail{(1, "Unavailable")})
    refused(b)
    bad : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Source.entropy.words(20)
    c : Result<&1, &1, U32 & String, String> <- Keys.generated(Keys.Words12{}, bad)
    refused(c)
    smoke(Keys.Words12{})
    smoke(Keys.Words24{})
    IO.print("BIP39 generation passed")
