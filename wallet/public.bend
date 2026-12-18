import Base
import ./psbt.bend as B
import ./origin.bend as D
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/address.bend as Addr
import ../bitcoin/tx.bend as Tx
import ../btc/path.bend as Path
import ../input.bend as Input
import ../decoding.bend as Decode
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

type Public is Data:
  Public{pub: B.Octets, chain: B.Octets}

def octets(pair: U32 & Array<U32>) -> B.Octets:
  (n, a) = pair
  Tx.of_bytes(Bytes.Bytes{n, a})

def digest(bytes: Bytes.Bytes) -> IO(B.Octets):
  Bytes.Bytes{n, a} = bytes
  do IO<B.Octets>:
    pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Crypto.sha256.words(n, a))
    return octets(pair)

def txid(tx: Tx.Tx) -> IO(B.Octets):
  do IO<B.Octets>:
    first : B.Octets <- digest(Tx.to_bytes(Tx.serialize.legacy(tx)))
    digest(Tx.to_bytes(first))

def mac(key: Bytes.Bytes, message: Bytes.Bytes) -> IO(B.Octets):
  Bytes.Bytes{n, a} = key
  Bytes.Bytes{m, b} = message
  do IO<B.Octets>:
    pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Crypto.hmac.words("SHA512", n, a, m, b))
    return octets(pair)

def tweak(tap: Bool, key: Bytes.Bytes, delta: Bytes.Bytes) -> IO(B.Octets):
  match tap key delta:
    case False{} Bytes.Bytes{n, a} Bytes.Bytes{m, b}:
      do IO<B.Octets>:
        pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Secp.pubkey.tweak_add.words(n, a, m, b))
        return octets(pair)
    case True{} Bytes.Bytes{n, a} Bytes.Bytes{m, b}:
      do IO<B.Octets>:
        pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Secp.xonly.tweak_add.words(n, a, m, b))
        return List.drop(&2, Nat, octets(pair), 1n)

def child(key: Public, index: Nat) -> IO(Public):
  Public{+pub, chain} = key
  do IO<Public>:
    +hash : B.Octets <- mac(Tx.to_bytes(chain), Tx.to_bytes(Bip.child.message(False{}, [], pub, index)))
    result : B.Octets <- tweak(False{}, Tx.to_bytes(pub), Tx.to_bytes(Bip.left(hash)))
    return Public{result, Bip.chain(hash)}

def hash160(b: Bytes.Bytes) -> IO(B.Octets):
  Bytes.Bytes{n, a} = b
  do IO<B.Octets>:
    pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Crypto.hash160.words(n, a))
    return octets(pair)

def witness(tap: Bool, pub: B.Octets) -> IO(B.Octets):
  match tap:
    case False{}:
      do IO<B.Octets>:
        hash : B.Octets <- hash160(Tx.to_bytes(pub))
        return Addr.segwit.script(0n, hash)
    case True{}:
      +x = List.drop(&2, Nat, pub, 1n)
      do IO<B.Octets>:
        +tag : B.Octets <- digest(Tx.to_bytes(Tx.octets("TapTweak")))
        hash : B.Octets <- digest(Tx.to_bytes(Tx.cat(tag, Tx.cat(tag, x))))
        result : B.Octets <- tweak(True{}, Tx.to_bytes(x), Tx.to_bytes(hash))
        return Addr.segwit.script(1n, result)

def steps(xs: List<&2, Bip.Step>) -> B.Octets:
  match xs:
    case Nil{}:
      []
    case Con{Bip.Step{n, hard}, rest}:
      Tx.cat(Tx.le(4n, Bip.child.number(hard, n)), steps(rest))

def account(key: Bip.Ext) -> IO(Public):
  match key:
    case Bip.Ext{_, _, _, _, chain, Bip.Public{pub}}:
      IO.pure(Public, Public{pub, chain})
    case _:
      IO.die(Public, 1, "Expected an account public key")

def decode(raw: Addr.Check, +path: List<&2, Bip.Step>, net: Addr.Network) -> IO(Public):
  Addr.Check{+payload, check} = raw
  do IO<Public>:
    first : B.Octets <- digest(Tx.to_bytes(payload))
    second : B.Octets <- digest(Tx.to_bytes(first))
    Input.check(Addr.same(List.take(&2, Nat, second, 4n), check) && D.key_ok(Bip.ext.read(payload), path, net), "Wrong account key")
    ext : Bip.Ext <- Input.require(Bip.Ext, Bip.ext.read(payload), "Invalid public key")
    account(ext)

def bind(key: Public, +tap: Bool, origin: B.Octets) -> IO(B.Key):
  Public{+pub, _} = key
  do IO<B.Key>:
    script : B.Octets <- witness(tap, pub)
    return B.OriginKey{tap, pub, origin, script, [], []}

def derive(+net: Addr.Network, fingerprint: String, +path: String, +xpub: String, +branch: Nat, +index: Nat) -> IO(B.Key):
  do IO<B.Key>:
    Input.bound_path(path)
    +base : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid account origin")
    tap : Bool <- Input.require(Bool, Path.kind(base, True{}, net), "Invalid account path")
    +fp : B.Octets <- Input.require(B.Octets, Decode.hex(fingerprint), "Invalid fingerprint")
    Input.check(Nat.is_eq(Tx.len(fp), 4n) && Nat.is_eq(String.length(xpub), 111n) && Nat.is_le(branch, 1n) && Nat.is_lt(index, 2147483648n), "Invalid public derivation")
    raw : Addr.Check <- Input.require(Addr.Check, Addr.check.split(xpub), "Invalid account key")
    root : Public <- decode(raw, base, net)
    chain : Public <- child(root, branch)
    leaf : Public <- child(chain, index)
    bind(leaf, tap, Tx.cat(fp, Tx.cat(steps(base), Tx.cat(Tx.le(4n, branch), Tx.le(4n, index)))))
