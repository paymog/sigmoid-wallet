import Base
import ./address.bend as Address
import ./asset.bend as Asset
import ./build.bend as B
import ../bitcoin/tx.bend as Tx
import ../input.bend as Input
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def spl.curve(buf: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32>):
  import "./curve.c"
  import "./curve.js"

def unpack(pair: U32 & Array<U32>) -> IO(B.Bytes):
  (n, a) = pair
  IO.pure(B.Bytes, Tx.of_bytes(Bytes.Bytes{n, a}))

def curve(buf: Bytes.Bytes) -> IO(U32):
  Bytes.Bytes{_, data} = buf
  IO.try(U32, spl.curve(data))

def choose(off: Bool, key: B.Bytes, next: Unit -> IO(B.Bytes)) -> IO(B.Bytes):
  match off:
    case True{}:
      IO.pure(B.Bytes, key)
    case False{}:
      next(Unit{})

def hash(data: Bytes.Bytes) -> IO(B.Bytes):
  Bytes.Bytes{n, buf} = data
  do IO<B.Bytes>:
    pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Crypto.sha256.words(n, buf))
    unpack(pair)

def derive(fuel: Nat, +prefix: B.Bytes, +suffix: B.Bytes) -> IO(B.Bytes):
  match fuel:
    case 0n:
      IO.die(B.Bytes, 1, "No associated token address")
    case 1n+ +k:
      do IO<B.Bytes>:
        +digest : B.Bytes <- hash(Tx.to_bytes(List.append(&2, Nat, prefix, k <> suffix)))
        on : U32 <- curve(Tx.to_bytes(digest))
        choose(U32.is_eq(on, 0), digest, u => derive(k, prefix, suffix))

def account(owner: B.Bytes, mint: B.Bytes) -> IO(B.Bytes):
  do IO<B.Bytes>:
    token : B.Bytes <- Input.require(B.Bytes, Address.decode(Asset.program()), "Invalid token program")
    ata : B.Bytes <- Input.require(B.Bytes, Address.decode("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL"), "Invalid associated program")
    derive(256n, List.append(&2, Nat, owner, List.append(&2, Nat, token, mint)), List.append(&2, Nat, ata, Tx.octets("ProgramDerivedAddress")))
