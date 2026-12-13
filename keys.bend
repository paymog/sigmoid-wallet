import Base
import ./input.bend as Input
import ./english.bend as English
import bend-kit-bitcoin@0.1.8.0/bip39.bend as Words
import bend-kit-bitcoin@0.1.8.0/bitcoin.bend as Btc
import bend-kit-bitcoin@0.1.8.0/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto

def derive(pair: String & String) -> IO(List<&2, Nat>):
  (+phrase, pass) = pair
  do IO<List<&2, Nat>>:
    +words : List<&2, String> = Words.split(phrase)
    Input.check(String.eq(Words.phrase(words), phrase), "Invalid mnemonic spacing")
    indices : Maybe<&2, List<&2, Nat>> = Words.indices(Words.split(English.text()), words)
    checked : Maybe<&2, List<&2, Nat>> <- Btc.mnemonic.verify(Btc.mnemonic.split(indices))
    entropy : List<&2, Nat> <- Input.require(List<&2, Nat>, checked, "Invalid English BIP39 mnemonic")
    seed : Bytes.Bytes <- IO.try(Bytes.Bytes, Btc.mnemonic.seed(phrase, pass))
    return Tx.of_bytes(seed)

def seed() -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    pair : String & String <- Input.secrets()
    derive(pair)

def hex(xs: List<&2, Nat>) -> String:
  Bytes.to_hex(Tx.to_bytes(xs))

def decoded(m: Maybe<&1, Bytes.Bytes>) -> IO(List<&2, Nat>):
  match m:
    case Some{b}:
      IO.pure(List<&2, Nat>, Tx.of_bytes(b))
    case None{}:
      IO.die(List<&2, Nat>, 1, "Invalid hexadecimal input")

def unhex(s: String) -> IO(List<&2, Nat>):
  decoded(Bytes.from_hex(s))

def hash(b: Bytes.Bytes) -> IO(List<&2, Nat>):
  Bytes.Bytes{n, a} = b
  do IO<List<&2, Nat>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.digest.words("KECCAK-256", n, a)
    IO.pass(List<&2, Nat>, Btc.digest.octets(r))

def keccak(xs: List<&2, Nat>) -> IO(List<&2, Nat>):
  hash(Tx.to_bytes(xs))

def wallet.words(op: U32, kn: U32, key: Array<U32>, n: U32, message: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/wallet.c"
  import "./effs/wallet.js"

def apply(op: U32, key: Bytes.Bytes, message: Bytes.Bytes) -> IO(List<&2, Nat>):
  Bytes.Bytes{kn, k} = key
  Bytes.Bytes{n, m} = message
  do IO<List<&2, Nat>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- wallet.words(op, kn, k, n, m)
    IO.pass(List<&2, Nat>, Btc.digest.octets(r))

def point(key: List<&2, Nat>) -> IO(List<&2, Nat>):
  apply(0, Tx.to_bytes(key), Tx.to_bytes([]))

def recoverable(key: List<&2, Nat>, digest: List<&2, Nat>) -> IO(List<&2, Nat>):
  apply(1, Tx.to_bytes(key), Tx.to_bytes(digest))

def edpub(key: List<&2, Nat>) -> IO(List<&2, Nat>):
  apply(2, Tx.to_bytes(key), Tx.to_bytes([]))

def edsign(key: List<&2, Nat>, msg: List<&2, Nat>) -> IO(List<&2, Nat>):
  apply(3, Tx.to_bytes(key), Tx.to_bytes(msg))
