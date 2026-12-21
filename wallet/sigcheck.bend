import Base
import ./approval.bend as A
import ./public.bend as Public
import ./returned.bend as R
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/address.bend as Addr
import ../btc/intent.bend as I
import ../input.bend as Input
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def prevouts(xs: List<&2, List<&2, P.Entry>>) -> IO(List<&2, Tx.TxOut>):
  match xs:
    case Nil{}:
      IO.pure(List<&2, Tx.TxOut>, [])
    case Con{head, rest}:
      do IO<List<&2, Tx.TxOut>>:
        output : Tx.TxOut <- Input.require(Tx.TxOut, P.in.witness_utxo(head), "Missing saved input value")
        tail : List<&2, Tx.TxOut> <- prevouts(rest)
        return output <> tail

# The octets of a signature message: each hashed piece becomes its SHA-256 or double SHA-256.
def message(ps: List<&2, Sig.Piece>) -> IO(R.Octets):
  match ps:
    case Nil{}:
      IO.pure(R.Octets, [])
    case Con{Sig.Raw{xs}, t}:
      do IO<R.Octets>:
        rest : R.Octets <- message(t)
        return Tx.cat(xs, rest)
    case Con{Sig.Hashed{xs}, t}:
      do IO<R.Octets>:
        hash : R.Octets <- Public.digest(Tx.to_bytes(xs))
        rest : R.Octets <- message(t)
        return Tx.cat(hash, rest)
    case Con{Sig.Hashed2{xs}, t}:
      do IO<R.Octets>:
        first : R.Octets <- Public.digest(Tx.to_bytes(xs))
        hash : R.Octets <- Public.digest(Tx.to_bytes(first))
        rest : R.Octets <- message(t)
        return Tx.cat(hash, rest)

def pack(pair: U32 & Array<U32>) -> Bytes.Bytes:
  (n, a) = pair
  Bytes.Bytes{n, a}

def compact(+mode: A.Mode, der: Bytes.Bytes) -> IO(Bytes.Bytes):
  Bytes.Bytes{n, a} = der
  do IO<Bytes.Bytes>:
    pair : U32 & Array<U32> <- A.checked(U32 & Array<U32>, mode, Secp.ecdsa.from_der.words(n, a))
    return pack(pair)

def ecdsa(+mode: A.Mode, pub: Bytes.Bytes, hash: Bytes.Bytes, sig: Bytes.Bytes) -> IO(Bool):
  match pub hash sig:
    case Bytes.Bytes{p, a} Bytes.Bytes{h, b} Bytes.Bytes{s, c}:
      A.checked(Bool, mode, Secp.ecdsa.verify.words(p, a, h, b, s, c))

def schnorr(+mode: A.Mode, key: Bytes.Bytes, hash: Bytes.Bytes, sig: Bytes.Bytes) -> IO(Bool):
  match key hash sig:
    case Bytes.Bytes{k, a} Bytes.Bytes{h, b} Bytes.Bytes{s, c}:
      A.checked(Bool, mode, Secp.schnorr.verify.words(k, a, h, b, s, c))

# Each signature is DER followed by the sighash byte, which the returned-signature policy fixes to ALL.
def partials(+mode: A.Mode, sigs: List<&2, P.PartialSig>, +hash: R.Octets) -> IO(Unit):
  match sigs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{P.PartialSig{pk, +sig}, rest}:
      do IO<Unit>:
        raw : Bytes.Bytes <- compact(mode, Tx.to_bytes(List.take(&2, Nat, sig, Nat.sub(Tx.len(sig), 1n))))
        ok : Bool <- ecdsa(mode, Tx.to_bytes(pk), Tx.to_bytes(hash), raw)
        A.check(mode, ok, "A signature does not verify against the saved plan")
        partials(mode, rest, hash)

# The message that the signer commits to. The shipped preimage refuses a spent output that does not pay the key.
def pieces(+mode: A.Mode, w: Maybe<&2, R.Octets>, key: Maybe<&2, R.Octets>, prev: Tx.TxOut, tx: Tx.Tx, i: Nat, prevs: List<&2, Tx.TxOut>) -> IO(List<&2, Sig.Piece>):
  match w key prev:
    case Some{+w} _ Tx.TxOut{value, script}:
      do IO<List<&2, Sig.Piece>>:
        program : R.Octets <- Public.digest(Tx.to_bytes(w))
        A.check(mode, P.same(script, Addr.segwit.script(0n, program)), "Saved witness script does not match the spent output")
        A.require(List<&2, Sig.Piece>, mode, Sig.bip143(tx, i, w, value, 1n), "Invalid saved input")
    case None{} Some{pk} _:
      do IO<List<&2, Sig.Piece>>:
        hash : R.Octets <- Public.hash160(Tx.to_bytes(pk))
        A.require(List<&2, Sig.Piece>, mode, I.preimage(I.Plan{tx, prevs}, i, I.Witness{hash}), "Saved key does not match the spent output")
    case None{} None{} _:
      A.fail(List<&2, Sig.Piece>, mode, "Missing saved key")

def segwit(+mode: A.Mode, prev: Tx.TxOut, +s: List<&2, P.Entry>, r: List<&2, P.Entry>, tx: Tx.Tx, i: Nat, prevs: List<&2, Tx.TxOut>) -> IO(Unit):
  do IO<Unit>:
    parts : List<&2, Sig.Piece> <- pieces(mode, P.get(s, [5n]), R.key(P.in.bip32_derivations(s)), prev, tx, i, prevs)
    body : R.Octets <- message(parts)
    first : R.Octets <- Public.digest(Tx.to_bytes(body))
    hash : R.Octets <- Public.digest(Tx.to_bytes(first))
    partials(mode, P.in.partial_sigs(r), hash)

# The output key is in the spent script, so a signature for another key fails here.
def taproot(+mode: A.Mode, prev: Tx.TxOut, sig: Maybe<&2, R.Octets>, tx: Tx.Tx, i: Nat, prevs: List<&2, Tx.TxOut>) -> IO(Unit):
  match prev sig:
    case Tx.TxOut{_, script} Some{+s}:
      +key = List.drop(&2, Nat, script, 2n)
      digest_mode = Bool.pick(I.Mode, Nat.is_eq(Tx.len(s), 65n), I.All{}, I.Default{})
      do IO<Unit>:
        parts : List<&2, Sig.Piece> <- A.require(List<&2, Sig.Piece>, mode, I.preimage(I.Plan{tx, prevs}, i, I.Tap{key, digest_mode}), "Invalid saved input")
        body : R.Octets <- message(parts)
        +tag : R.Octets <- Public.digest(Tx.to_bytes(Tx.octets("TapSighash")))
        hash : R.Octets <- Public.digest(Tx.to_bytes(Tx.cat(tag, Tx.cat(tag, body))))
        ok : Bool <- schnorr(mode, Tx.to_bytes(key), Tx.to_bytes(hash), Tx.to_bytes(List.take(&2, Nat, s, 64n)))
        A.check(mode, ok, "A signature does not verify against the saved plan")
    case _ None{}:
      A.fail(Unit, mode, "Missing Taproot signature")

def input(+mode: A.Mode, tap: Bool, prev: Tx.TxOut, s: List<&2, P.Entry>, +r: List<&2, P.Entry>, tx: Tx.Tx, i: Nat, prevs: List<&2, Tx.TxOut>) -> IO(Unit):
  match tap:
    case True{}:
      taproot(mode, prev, P.in.tap_key_sig(r), tx, i, prevs)
    case False{}:
      segwit(mode, prev, s, r, tx, i, prevs)

def inputs(+mode: A.Mode, ss: List<&2, List<&2, P.Entry>>, rs: List<&2, List<&2, P.Entry>>, outs: List<&2, Tx.TxOut>, +tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>) -> IO(Unit):
  match ss rs outs:
    case Nil{} Nil{} Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+s, st} Con{r, rt} Con{prev, pt}:
      do IO<Unit>:
        input(mode, R.taproot(P.in.tap_bip32_derivations(s)), prev, s, r, tx, i, prevs)
        inputs(mode, st, rt, pt, tx, 1n+i, prevs)
    case _ _ _:
      A.fail(Unit, mode, "Returned inputs differ from the saved plan")

# Verifies every returned signature with libsecp256k1 against the message that the saved plan fixes.
def verify(+mode: A.Mode, saved: P.Psbt, returned: P.Psbt) -> IO(Unit):
  match saved returned:
    case P.Psbt{g, +ins, outs} P.Psbt{_, rins, _}:
      do IO<Unit>:
        tx : Tx.Tx <- A.require(Tx.Tx, mode, P.tx(P.Psbt{g, ins, outs}), "Missing saved transaction")
        +prevs : List<&2, Tx.TxOut> <- prevouts(ins)
        inputs(mode, ins, rins, prevs, tx, 0n, prevs)
