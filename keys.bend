import Base
import ./decoding.bend as Decoding
import ./input.bend as Input
import ./source.bend as Source
import ./policy.bend as Policy
import ./bitcoin/bitcoin.bend as Btc
import ./bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto

def for_sign(-T: Data, mode: Policy.Mode, secret: T) -> Maybe<&2, T>:
  match mode:
    case Policy.Review{}:
      None{}
    case Policy.Sign{_}:
      Some{secret}

def unlock(-T: Data, key: Maybe<&2, T>) -> IO(T):
  Input.require(T, key, "Signing key unavailable during review")

type Strength is Data:
  Words12{}
  Words24{}

def size(strength: Strength) -> U32:
  match strength:
    case Words12{}:
      16
    case Words24{}:
      32

def generated(strength: Strength, result: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(Result<&1, &1, U32 & String, String>):
  match result:
    case Fail{e}:
      IO.pure(Result<&1, &1, U32 & String, String>, Fail{e})
    case Done{(+n, words)}:
      Bool.pick(Unit -> IO(Result<&1, &1, U32 & String, String>), U32.is_eq(n, size(strength)),
        _ => Btc.mnemonic(Tx.of_bytes(Bytes.Bytes{n, words})),
        _ => IO.pure(Result<&1, &1, U32 & String, String>, Fail{(1, "Wrong entropy length")}))(Unit{})

def generate(+strength: Strength) -> IO(String):
  do IO<String>:
    data : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Source.entropy.words(size(strength))
    IO.try(String, generated(strength, data))

def derive(pair: String & String) -> IO(List<&2, Nat>):
  (+phrase, pass) = pair
  do IO<List<&2, Nat>>:
    checked : Maybe<&2, List<&2, Nat>> <- Btc.mnemonic.check(phrase)
    entropy : List<&2, Nat> <- Input.require(List<&2, Nat>, checked, "Invalid English BIP39 mnemonic")
    seed : Bytes.Bytes <- IO.try(Bytes.Bytes, Btc.mnemonic.seed(phrase, pass))
    return Tx.of_bytes(seed)

def seed() -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    pair : String & String <- Source.secrets()
    derive(pair)

def hex(xs: List<&2, Nat>) -> String:
  Decoding.hex_encode(xs)

def unhex(s: String) -> IO(List<&2, Nat>):
  Input.require(List<&2, Nat>, Decoding.hex(s), "Invalid hexadecimal input")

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
