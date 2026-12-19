import Base
import ./clock.bend as Clock
import ./second.bend as D
import ./rules.bend as R
import ./state.bend as State
import ./facts.bend as F
import ../approval.bend as Approval
import ../input.bend as Input
import ../keys.bend as Keys
import ../source.bend as Source
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip32
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-files@0.5.0.0/files.bend as Fs
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp

def secret(seed: List<&2, Nat>) -> IO(Bytes.Bytes):
  do IO<Bytes.Bytes>:
    ext : Bip32.Ext <- IO.try(Bip32.Ext, Btc.derive.seed(Addr.Main{}, seed, [Bip32.Step{165n, True{}}, Bip32.Step{0n, True{}}]))
    key : List<&2, Nat> <- Input.require(List<&2, Nat>, Bip32.secret(ext), "Missing approval secret")
    return Tx.to_bytes(key)

def own(seed: List<&2, Nat>) -> IO(String):
  do IO<String>:
    key : Bytes.Bytes <- secret(seed)
    pub : List<&2, Nat> <- IO.try(List<&2, Nat>, Btc.xonly.b(key))
    return Keys.hex(pub)

def approver() -> IO(Unit):
  do IO<Unit>:
    seed : List<&2, Nat> <- Keys.seed()
    pub : String <- own(seed)
    IO.print(pub)

def digest(code: String, expiry: String) -> IO(U32 & Array<U32>):
  Approval.digest(Bytes.from_string(D.message(code, expiry)))

def sign(key: Bytes.Bytes, digest: U32 & Array<U32>, aux: U32 & Array<U32>) -> IO(String):
  Bytes.Bytes{k, sk} = key
  (n, msg) = digest
  (m, random) = aux
  do IO<String>:
    raw : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.schnorr.sign.words(k, sk, n, msg, m, random)
    sig : List<&2, Nat> <- IO.pass(List<&2, Nat>, Btc.digest.octets(raw))
    return Keys.hex(sig)

def attest(+code: String, +expiry: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(R.hex(code, 64n), "Invalid review code")
    Input.check(D.timestamp(expiry), "Invalid expiry")
    now : Nat <- Clock.now()
    Input.check(D.current(now, Nat.read(expiry)), "Expiry must be within the next seven days")
    seed : List<&2, Nat> <- Keys.seed()
    key : Bytes.Bytes <- secret(seed)
    hash : U32 & Array<U32> <- digest(code, expiry)
    aux : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Source.entropy.words(32))
    signature : String <- sign(key, hash, aux)
    IO.write(D.show(D.Attestation{code, expiry, signature}))

def schnorr(key: Bytes.Bytes, hash: U32 & Array<U32>, sig: Bytes.Bytes) -> IO(Bool):
  Bytes.Bytes{k, pk} = key
  (n, msg) = hash
  Bytes.Bytes{s, signature} = sig
  IO.try(Bool, Secp.schnorr.verify.words(k, pk, n, msg, s, signature))

def verify(key: Maybe<&2, String>, found: Maybe<&2, D.Attestation>) -> IO(Bool):
  match key found:
    case Some{pk} Some{D.Attestation{code, expiry, signature}}:
      do IO<Bool>:
        pub : List<&2, Nat> <- Keys.unhex(pk)
        sig : List<&2, Nat> <- Keys.unhex(signature)
        hash : U32 & Array<U32> <- digest(code, expiry)
        schnorr(Tx.to_bytes(pub), hash, Tx.to_bytes(sig))
    case _ _:
      IO.pure(Bool, False{})

def finish(pair: File & Result<&1, &1, U32 & String, String>, size: U32) -> IO(Maybe<&2, D.Attestation>):
  (f, result) = pair
  do IO<Maybe<&2, D.Attestation>>:
    File.close(f)
    +text : String <- IO.pass(String, result)
    Input.check(Nat.is_eq(String.length(text), U32.to_nat(size)), "Incomplete or non-ASCII attestation")
    return D.parse(text)

def read(result: Result<&1, &1, U32 & String, Fs.Info>, path: String) -> IO(Maybe<&2, D.Attestation>):
  match result:
    case Fail{(2, _)}:
      IO.pure(Maybe<&2, D.Attestation>, None{})
    case Fail{(_, error)}:
      IO.die(Maybe<&2, D.Attestation>, 1, error)
    case Done{Fs.Info{Fs.Regular{}, (0, +size), _}}:
      do IO<Maybe<&2, D.Attestation>>:
        Input.check(U32.is_le(size, 256), "Attestation exceeds 256 bytes")
        f : File <- IO.try(File, File.open(path, "r"))
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, 257)
        finish(pair, size)
    case Done{_}:
      IO.die(Maybe<&2, D.Attestation>, 1, "Invalid attestation file")

def load(+code: String) -> IO(Maybe<&2, D.Attestation>):
  do IO<Maybe<&2, D.Attestation>>:
    Input.check(R.hex(code, 64n), "Invalid review code")
    home : String <- State.home()
    +path : String = home ++ "/approvals/" ++ code ++ ".attest"
    result : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path)
    read(result, path)

def evaluate(+need: Maybe<&2, Bool>, +key: Maybe<&2, String>, +code: String, own: String) -> IO(List<&2, String>):
  match need:
    case Some{True{}}:
      do IO<List<&2, String>>:
        +found : Maybe<&2, D.Attestation> <- Bool.pick(Unit -> IO(Maybe<&2, D.Attestation>), String.is_empty(code), _ => IO.pure(Maybe<&2, D.Attestation>, None{}), _ => load(code))(Unit{})
        ok : Bool <- verify(key, found)
        now : Nat <- Clock.now()
        return D.check(Some{True{}}, key, code, now, own, found, ok)
    case _:
      IO.pure(List<&2, String>, D.check(need, key, code, 0n, own, None{}, False{}))

def explain(+rules: R.Rules, facts: F.Facts, code: String) -> IO(List<&2, String>):
  F.Facts{_, _, _, id, xs, _} = facts
  do IO<List<&2, String>>:
    total : Word(256n) <- Input.require(Word(256n), F.total(xs), "Payment total overflow")
    evaluate(D.required(rules, id, total), R.approver(rules), code, "")
