# Bitcoin transaction hashes, addresses, key derivation and signing primitives.
import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp
import bend-kit-unicode@0.1.1.0/unicode.bend as Uni
import ./tx.bend as Tx
import ./sighash.bend as Sig
import ./psbt.bend as Psbt
import ./address.bend as Addr
import ./bip39.bend as Bip39
import ./english.bend as English
import ./bip32.bend as Bip32
import ./derivation-program.bend as Derive

def hash.of(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        return Fail{e}
    case Done{(+n, a)}:
      Crypto.sha256.words(n, a)

# Double SHA-256, as Bitcoin hashes transactions and blocks.
def hash256(b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+n, a} = b
  do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.sha256.words(n, a)
    hash.of(r)

# The txid in internal byte order: hash256 of the legacy form. Block explorers show it reversed.
def txid(+tx: Tx.Tx) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  hash256(Tx.to_bytes(Tx.serialize.legacy(tx)))

# The wtxid: hash256 of the full serialization (BIP141).
def wtxid(+tx: Tx.Tx) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  hash256(Tx.to_bytes(Tx.serialize(tx)))

def sha256(b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+n, a} = b
  Crypto.sha256.words(n, a)

def joined(r: Result<&1, &1, U32 & String, Bytes.Bytes>, h: Result<&1, &1, U32 & String, U32 & Array<U32>>) ->
  Result<&1, &1, U32 & String, Bytes.Bytes>:
  match r h:
    case Done{b} Done{(+n, a)}:
      Done{Bytes.append(Bytes.Bytes{n, a}, b)}
    case Fail{e} _:
      Fail{e}
    case Done{b} Fail{e}:
      Fail{e}

def raw(+xs: List<&2, Nat>, r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> Result<&1, &1, U32 & String, Bytes.Bytes>:
  match r:
    case Done{b}:
      Done{Bytes.append(Tx.to_bytes(xs), b)}
    case Fail{e}:
      Fail{e}

# The octets of a signature message: each hashed piece becomes its SHA-256 or double SHA-256.
def message(ps: List<&2, Sig.Piece>) -> IO(Result<&1, &1, U32 & String, Bytes.Bytes>):
  match ps:
    case Nil{}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        return Done{Bytes.new(0)}
    case Con{Sig.Raw{+xs}, t}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(t)
        return raw(xs, r)
    case Con{Sig.Hashed{+xs}, t}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(t)
        h : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256(Tx.to_bytes(xs))
        return joined(r, h)
    case Con{Sig.Hashed2{+xs}, t}:
      do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(t)
        h : Result<&1, &1, U32 & String, U32 & Array<U32>> <- hash256(Tx.to_bytes(xs))
        return joined(r, h)

def missing() -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
    return Fail{(22, "no signature message for this input and type")}

def hash.msg(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        return Fail{e}
    case Done{b}:
      hash256(b)

def sighash.v0(m: Maybe<&2, List<&2, Sig.Piece>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match m:
    case None{}:
      missing()
    case Some{+ps}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(ps)
        hash.msg(r)

# The BIP143 sighash of input i, which spends script code sc holding amount a, with type t.
# Fails when input i is missing, or for SINGLE when output i is missing.
def sighash.bip143(+tx: Tx.Tx, +i: Nat, +sc: List<&2, Nat>, +a: Tx.Sats, +t: Nat) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  sighash.v0(Sig.bip143(tx, i, sc, a, t))

# SHA-256("TapSighash"), which BIP341 puts twice before the message.
def tag.half() -> List<&2, Nat>:
  [244n, 10n, 72n, 223n, 75n, 42n, 112n, 200n, 180n, 146n, 75n, 242n, 101n, 70n, 97n, 237n, 61n, 149n, 253n, 102n, 163n, 19n, 235n, 135n, 35n, 117n, 151n, 198n, 40n, 228n, 160n, 49n]

def tag() -> List<&2, Nat>:
  Tx.cat(tag.half(), tag.half())

def hash.tap(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        return Fail{e}
    case Done{b}:
      sha256(Bytes.append(Tx.to_bytes(tag()), b))

def sighash.v1(m: Maybe<&2, List<&2, Sig.Piece>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match m:
    case None{}:
      missing()
    case Some{+ps}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        r : Result<&1, &1, U32 & String, Bytes.Bytes> <- message(ps)
        hash.tap(r)

# The BIP341 key path sighash of input i with type t and optional annex ax. prevs are the spent outputs, in input order.
def sighash.bip341(+tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +t: Nat, ax: Maybe<&2, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  sighash.v1(Sig.bip341(tx, i, prevs, t, ax))

def four(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> Result<&1, &1, U32 & String, List<&2, Nat>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{(+n, a)}:
      Done{List.take(&2, Nat, Tx.of_bytes(Bytes.Bytes{n, a}), 4n)}

# The Base58Check checksum: the first four octets of hash256 of the payload.
def checksum(+payload: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- hash256(Tx.to_bytes(payload))
    return four(r)

def check.text(+payload: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, String>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+c}:
      Done{Addr.check.encode(payload, c)}

def base58check.encode(+payload: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    r : Result<&1, &1, U32 & String, List<&2, Nat>> <- checksum(payload)
    return check.text(payload, r)

def check.match(+payload: List<&2, Nat>, +c: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match r:
    case Fail{e}:
      None{}
    case Done{+want}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Addr.same(want, c), Some{payload}, None{})

def check.verify(m: Maybe<&2, Addr.Check>) -> IO(Maybe<&2, List<&2, Nat>>):
  match m:
    case None{}:
      do IO<Maybe<&2, List<&2, Nat>>>:
        return None{}
    case Some{Addr.Check{+payload, +c}}:
      do IO<Maybe<&2, List<&2, Nat>>>:
        r : Result<&1, &1, U32 & String, List<&2, Nat>> <- checksum(payload)
        return check.match(payload, c, r)

# The payload of a Base58Check string whose checksum matches, or None.
def base58check.decode(+s: String) -> IO(Maybe<&2, List<&2, Nat>>):
  check.verify(Addr.check.split(s))

def ok.text(+s: String) -> IO(Result<&1, &1, U32 & String, String>):
  do IO<Result<&1, &1, U32 & String, String>>:
    return Done{s}

# The address of a scriptPubKey on network n.
def address(+n: Addr.Network, s: Addr.Script) -> IO(Result<&1, &1, U32 & String, String>):
  match s:
    case Addr.P2PKH{+h}:
      base58check.encode(Con{Addr.p2pkh.prefix(n), h})
    case Addr.P2WPKH{+h}:
      ok.text(Addr.segwit.encode(n, 0n, h))
    case Addr.P2TR{+k}:
      ok.text(Addr.segwit.encode(n, 1n, k))

def witness.script(m: Maybe<&2, Addr.Witness>) -> Maybe<&2, Addr.Script>:
  match m:
    case Some{Addr.Witness{0n, +p}}:
      Bool.pick(Maybe<&2, Addr.Script>, Nat.is_eq(Tx.len(p), 20n), Some{Addr.P2WPKH{p}}, None{})
    case Some{Addr.Witness{1n, +p}}:
      Bool.pick(Maybe<&2, Addr.Script>, Nat.is_eq(Tx.len(p), 32n), Some{Addr.P2TR{p}}, None{})
    case _:
      None{}

def p2pkh.of(+n: Addr.Network, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Addr.Script>:
  match m:
    case Some{Con{+p, +h}}:
      Bool.pick(Maybe<&2, Addr.Script>, Bool.and(Nat.is_eq(p, Addr.p2pkh.prefix(n)), Nat.is_eq(Tx.len(h), 20n)), Some{Addr.P2PKH{h}}, None{})
    case _:
      None{}

def p2pkh.read(+n: Addr.Network, +a: String) -> IO(Maybe<&2, Addr.Script>):
  do IO<Maybe<&2, Addr.Script>>:
    m : Maybe<&2, List<&2, Nat>> <- base58check.decode(a)
    return p2pkh.of(n, m)

def script.or(m: Maybe<&2, Addr.Script>, +n: Addr.Network, +a: String) -> IO(Maybe<&2, Addr.Script>):
  match m:
    case Some{+s}:
      do IO<Maybe<&2, Addr.Script>>:
        return Some{s}
    case None{}:
      p2pkh.read(n, a)

# The P2PKH, P2WPKH, or P2TR scriptPubKey of an address on network n, or None.
def address.script(+n: Addr.Network, +a: String) -> IO(Maybe<&2, Addr.Script>):
  script.or(witness.script(Addr.segwit.decode(n, a)), n, a)

# A WIF private key on network n, for a compressed public key.
def wif.encode(+n: Addr.Network, +key: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, String>):
  base58check.encode(Con{Addr.wif.prefix(n), Tx.cat(key, [1n])})

def wif.of(+n: Addr.Network, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match m:
    case Some{Con{+p, +rest}}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Bool.and(Nat.is_eq(p, Addr.wif.prefix(n)), Bool.and(Nat.is_eq(Tx.len(rest), 33n), Addr.same(List.drop(&2, Nat, rest, 32n), [1n]))),
        Some{List.take(&2, Nat, rest, 32n)}, None{})
    case _:
      None{}

# The 32-octet private key of a compressed WIF on network n, or None.
def wif.decode(+n: Addr.Network, +s: String) -> IO(Maybe<&2, List<&2, Nat>>):
  do IO<Maybe<&2, List<&2, Nat>>>:
    m : Maybe<&2, List<&2, Nat>> <- base58check.decode(s)
    return wif.of(n, m)

def digest.octets(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> Result<&1, &1, U32 & String, List<&2, Nat>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{(+n, a)}:
      Done{Tx.of_bytes(Bytes.Bytes{n, a})}

def mnemonic.words(m: Maybe<&2, List<&2, String>>) -> Result<&1, &1, U32 & String, String>:
  match m:
    case None{}:
      Fail{(22, "bip39: word index out of range")}
    case Some{+ws}:
      Done{Bip39.phrase(ws)}

def mnemonic.text(+ent: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, String>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+d}:
      mnemonic.words(Bip39.words(English.english(), Bip39.to_indices(ent, Bip39.checksum(Tx.len(ent), d))))

def mnemonic.go(m: Maybe<&2, Bip39.Strength>, +ent: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, String>):
  match m:
    case None{}:
      do IO<Result<&1, &1, U32 & String, String>>:
        return Fail{(22, "bip39: entropy must be 16, 20, 24, 28, or 32 octets")}
    case Some{+s}:
      do IO<Result<&1, &1, U32 & String, String>>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256(Tx.to_bytes(ent))
        return mnemonic.text(ent, digest.octets(r))

# The BIP39 English mnemonic of 16, 20, 24, 28, or 32 octets of entropy.
def mnemonic(+ent: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, String>):
  mnemonic.go(Bip39.strength(Tx.len(ent)), ent)

def mnemonic.match(+ent: List<&2, Nat>, +cs: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match r:
    case Fail{e}:
      None{}
    case Done{+d}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Addr.same(Bip39.checksum(Tx.len(ent), d), cs), Some{ent}, None{})

def mnemonic.verify(m: Maybe<&2, Bip39.Split>) -> IO(Maybe<&2, List<&2, Nat>>):
  match m:
    case None{}:
      do IO<Maybe<&2, List<&2, Nat>>>:
        return None{}
    case Some{Bip39.Split{+ent, +cs}}:
      do IO<Maybe<&2, List<&2, Nat>>>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256(Tx.to_bytes(ent))
        return mnemonic.match(ent, cs, digest.octets(r))

def mnemonic.split(m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Bip39.Split>:
  match m:
    case None{}:
      None{}
    case Some{+ix}:
      Bip39.from_indices(ix)

def mnemonic.words.ok(ok: Bool, +ws: List<&2, String>) -> Maybe<&2, List<&2, Nat>>:
  match ok:
    case True{}:
      Bip39.indices(English.english(), ws)
    case False{}:
      None{}

# The entropy of a mnemonic, or None unless its words are English BIP39 words split by single spaces and its checksum matches.
def mnemonic.check(+s: String) -> IO(Maybe<&2, List<&2, Nat>>):
  +ws = Bip39.split(s)
  mnemonic.verify(mnemonic.split(mnemonic.words.ok(String.eq(Bip39.phrase(ws), s), ws)))

# The UTF-8 octets of one code point (RFC 3629).
def utf8.cp(+c: Nat) -> List<&2, Nat>:
  +t1 = Nat.add(128n, Nat.mod(c, 64n))
  +t2 = Nat.add(128n, Nat.mod(Nat.div(c, 64n), 64n))
  +t3 = Nat.add(128n, Nat.mod(Nat.div(c, 4096n), 64n))
  Bool.pick(List<&2, Nat>, Nat.is_lt(c, 128n), [c],
  Bool.pick(List<&2, Nat>, Nat.is_lt(c, 2048n), [Nat.add(192n, Nat.div(c, 64n)), t1],
  Bool.pick(List<&2, Nat>, Nat.is_lt(c, 65536n), [Nat.add(224n, Nat.div(c, 4096n)), t2, t1],
    [Nat.add(240n, Nat.div(c, 262144n)), t3, t2, t1])))

def utf8(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{+c}, t}:
      Tx.cat(utf8.cp(U32.to_nat(c)), utf8(t))

def seed.of(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> Result<&1, &1, U32 & String, Bytes.Bytes>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{(+n, a)}:
      Done{Bytes.Bytes{n, a}}

def seed.run(p: Bytes.Bytes, s: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, Bytes.Bytes>):
  Bytes.Bytes{+pn, pa} = p
  Bytes.Bytes{+sn, sa} = s
  do IO<Result<&1, &1, U32 & String, Bytes.Bytes>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.pbkdf2.words("SHA512", pn, pa, sn, sa, 2048, 64)
    return seed.of(r)

# The 64-octet BIP39 seed: PBKDF2-HMAC-SHA512 of the UTF-8 NFKD mnemonic, salt "mnemonic" ++ the NFKD passphrase, 2048 rounds.
def mnemonic.seed(+s: String, +pass: String) -> IO(Result<&1, &1, U32 & String, Bytes.Bytes>):
  seed.run(Tx.to_bytes(utf8(Uni.nfkd(s))), Tx.to_bytes(utf8(Uni.nfkd("mnemonic" ++ pass))))

# An extended key as xprv, xpub, tprv, or tpub text: Base58Check of its 78 octets.
def ext.encode(e: Bip32.Ext) -> IO(Result<&1, &1, U32 & String, String>):
  base58check.encode(Bip32.ext.octets(e))

def ext.check(m: Maybe<&2, Bip32.Ext>) -> Maybe<&2, Bip32.Ext>:
  match m:
    case None{}:
      None{}
    case Some{+e}:
      Bool.pick(Maybe<&2, Bip32.Ext>, Bip32.ext.valid(e), Some{e}, None{})

def ext.of(m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Bip32.Ext>:
  match m:
    case None{}:
      None{}
    case Some{+xs}:
      ext.check(Bip32.ext.read(xs))

def ext.decode.shape(+s: String) -> IO(Maybe<&2, Bip32.Ext>):
  do IO<Maybe<&2, Bip32.Ext>>:
    m : Maybe<&2, List<&2, Nat>> <- base58check.decode(s)
    return ext.of(m)


def secp.pub.b(b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  Bytes.Bytes{+n, a} = b
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.pubkey.create.words(n, a)
    return digest.octets(r)

# The 33-octet compressed public key of a secret key.
def pubkey(+k: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  secp.pub.b(Tx.to_bytes(k))

def tweak.b(priv: Bool, k: Bytes.Bytes, t: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  match priv:
    case True{}:
      Bytes.Bytes{+kn, ka} = k
      Bytes.Bytes{+tn, ta} = t
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.seckey.tweak_add.words(kn, ka, tn, ta)
        return digest.octets(r)
    case False{}:
      Bytes.Bytes{+kn, ka} = k
      Bytes.Bytes{+tn, ta} = t
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.pubkey.tweak_add.words(kn, ka, tn, ta)
        return digest.octets(r)

def hmac512.b(k: Bytes.Bytes, d: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  Bytes.Bytes{+kn, ka} = k
  Bytes.Bytes{+dn, da} = d
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.hmac.words("SHA512", kn, ka, dn, da)
    return digest.octets(r)

def hash160.b(b: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  Bytes.Bytes{+n, a} = b
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.hash160.words(n, a)
    return digest.octets(r)

def xonly.b(k: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  Bytes.Bytes{+kn, ka} = k
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.xonly.create.words(kn, ka)
    return digest.octets(r)

def seckey.tweak.b(k: Bytes.Bytes, t: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  Bytes.Bytes{+kn, ka} = k
  Bytes.Bytes{+tn, ta} = t
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.seckey.xonly_tweak_add.words(kn, ka, tn, ta)
    return digest.octets(r)

def Derivation(-A: Type) -> Type:
  IO(Result<&1, &1, U32 & String, A>)

def derive.pure(-A: Type, x: A) -> Derivation(A):
  IO.pure(Result<&1, &1, U32 & String, A>, Done{x})

def derive.fail(-A: Type, why: String) -> Derivation(A):
  IO.pure(Result<&1, &1, U32 & String, A>, Fail{(22, why)})

def derive.resume(-A: Type, -B: Type, r: Result<&1, &1, U32 & String, A>, f: A -> Derivation(B)) -> Derivation(B):
  match r:
    case Fail{e}:
      IO.pure(Result<&1, &1, U32 & String, B>, Fail{e})
    case Done{x}:
      f(x)

def derive.bind(-A: Type, -B: Type, m: Derivation(A), f: A -> Derivation(B)) -> Derivation(B):
  do IO<Result<&1, &1, U32 & String, B>>:
    r : Result<&1, &1, U32 & String, A> <- m
    derive.resume(A, B, r, f)

def derive.tweaked(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, List<&2, Nat>>:
  match r:
    case Fail{_}:
      Fail{(22, "bip32: invalid child key; use the next index")}
    case Done{k}:
      Done{k}

def derive.ask(q: Derive.Request) -> Derivation(List<&2, Nat>):
  match q:
    case Derive.Hmac512{k, data}:
      hmac512.b(Tx.to_bytes(k), Tx.to_bytes(data))
    case Derive.Compressed{k}:
      pubkey(k)
    case Derive.Hash160{pub}:
      hash160.b(Tx.to_bytes(pub))
    case Derive.Tweak{priv, k, tweak}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        r : Result<&1, &1, U32 & String, List<&2, Nat>> <- tweak.b(priv, Tx.to_bytes(k), Tx.to_bytes(tweak))
        return derive.tweaked(r)
    case Derive.Sha256{message}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256(Tx.to_bytes(message))
        return digest.octets(r)
    case Derive.XOnlyTweak{k, tweak}:
      seckey.tweak.b(Tx.to_bytes(k), Tx.to_bytes(tweak))
    case Derive.XOnlyPublic{k}:
      xonly.b(Tx.to_bytes(k))

# The BIP32 master key of a seed (16 to 64 octets): HMAC-SHA512 under the key "Bitcoin seed".
def master(n: Addr.Network, seed: List<&2, Nat>) -> Derivation(Bip32.Ext):
  Derive.master(~Derivation, ~derive.pure, ~derive.bind, ~derive.fail, ~derive.ask, n, seed)

def derive.step(s: Bip32.Step, e: Bip32.Ext) -> Derivation(Bip32.Ext):
  Derive.step(~Derivation, ~derive.pure, ~derive.bind, ~derive.fail, ~derive.ask, s, e)

# The child of an extended key at index i (below 2^31), hardened or not (BIP32 CKDpriv and CKDpub).
def ckd(e: Bip32.Ext, i: Nat, hard: Bool) -> Derivation(Bip32.Ext):
  derive.step(Bip32.Step{i, hard}, e)

def neuter.of(+v: Nat, +d: Nat, +fp: List<&2, Nat>, +c: Nat, +cc: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, Bip32.Ext>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+p}:
      Done{Bip32.Ext{Bip32.pub.of(v), d, fp, c, cc, Bip32.Public{p}}}

# The extended public key of an extended key: xprv to xpub, tprv to tpub.
def neuter(e: Bip32.Ext) -> IO(Result<&1, &1, U32 & String, Bip32.Ext>):
  match e:
    case Bip32.Ext{+v, +d, +fp, +c, +cc, Bip32.Private{+k}}:
      do IO<Result<&1, &1, U32 & String, Bip32.Ext>>:
        r : Result<&1, &1, U32 & String, List<&2, Nat>> <- pubkey(k)
        return neuter.of(v, d, fp, c, cc, r)
    case Bip32.Ext{+v, +d, +fp, +c, +cc, Bip32.Public{+p}}:
      do IO<Result<&1, &1, U32 & String, Bip32.Ext>>:
        return Done{Bip32.Ext{v, d, fp, c, cc, Bip32.Public{p}}}

# The key at a path below an extended key, one CKD step per path step.
def derive(p: List<&2, Bip32.Step>, e: Bip32.Ext) -> Derivation(Bip32.Ext):
  Derive.derive(~Derivation, ~derive.pure, ~derive.bind, ~derive.fail, ~derive.ask, p, e)

def derive.seed(net: Addr.Network, seed: List<&2, Nat>, path: List<&2, Bip32.Step>) -> Derivation(Bip32.Ext):
  Derive.seed.path(~Derivation, ~derive.pure, ~derive.bind, ~derive.fail, ~derive.ask, net, seed, path)

def signer(e: Bip32.Ext) -> Derivation(Derive.Signer):
  Derive.compressed(~Derivation, ~derive.pure, ~derive.bind, ~derive.fail, ~derive.ask, e)

def taproot.signer(s: Derive.Signer) -> Derivation(Derive.Signer):
  Derive.taproot(~Derivation, ~derive.pure, ~derive.bind, ~derive.ask, s)

def key.checked(+e: Bip32.Ext, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Maybe<&2, Bip32.Ext>:
  match r:
    case Fail{x}:
      None{}
    case Done{+p}:
      Some{e}

def key.check.ext(+e: Bip32.Ext, x: Bip32.Ext) -> IO(Maybe<&2, Bip32.Ext>):
  match x:
    case Bip32.Ext{+v, +d, +fp, +c, +cc, Bip32.Private{+k}}:
      do IO<Maybe<&2, Bip32.Ext>>:
        return Bool.pick(Maybe<&2, Bip32.Ext>, Bip32.seckey.ok(k), Some{e}, None{})
    case Bip32.Ext{+v, +d, +fp, +c, +cc, Bip32.Public{+p}}:
      do IO<Maybe<&2, Bip32.Ext>>:
        r : Result<&1, &1, U32 & String, List<&2, Nat>> <- tweak.b(False{}, Tx.to_bytes(p), Tx.to_bytes(Addr.zeros(32n)))
        return key.checked(e, r)

def key.check(m: Maybe<&2, Bip32.Ext>) -> IO(Maybe<&2, Bip32.Ext>):
  match m:
    case None{}:
      do IO<Maybe<&2, Bip32.Ext>>:
        return None{}
    case Some{+e}:
      key.check.ext(e, e)

# The extended key of xprv, xpub, tprv, or tpub text, or None for a bad checksum, length, version, key prefix, depth-0 field, or key off the curve.
def ext.decode(+s: String) -> IO(Maybe<&2, Bip32.Ext>):
  do IO<Maybe<&2, Bip32.Ext>>:
    m : Maybe<&2, Bip32.Ext> <- ext.decode.shape(s)
    key.check(m)

def fail.l(e: U32 & String) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    return Fail{e}

def tagged.go(+msg: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  match r:
    case Fail{e}:
      fail.l(e)
    case Done{+th}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        h : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256(Tx.to_bytes(Derive.tagged.message(th, msg)))
        return digest.octets(h)

# The BIP340 tagged hash: SHA-256 of SHA-256(tag) twice, then the message.
def tagged(+tag: String, +msg: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- sha256(Tx.to_bytes(Tx.octets(tag)))
    tagged.go(msg, digest.octets(r))

def or.nil(m: Maybe<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match m:
    case None{}:
      Nil{}
    case Some{+x}:
      x

# The BIP341 tweak of an x-only internal key and an optional script tree Merkle root.
def taproot.tweak(+internal: List<&2, Nat>, +root: Maybe<&2, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  tagged("TapTweak", Tx.cat(internal, or.nil(root)))

def xonly.tweak.b(x: Bytes.Bytes, t: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  Bytes.Bytes{+xn, xa} = x
  Bytes.Bytes{+tn, ta} = t
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.xonly.tweak_add.words(xn, xa, tn, ta)
    return digest.octets(r)

def drop.parity(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, List<&2, Nat>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+k}:
      Done{List.drop(&2, Nat, k, 1n)}

def output.go(+internal: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  match r:
    case Fail{e}:
      fail.l(e)
    case Done{+t}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        q : Result<&1, &1, U32 & String, List<&2, Nat>> <- xonly.tweak.b(Tx.to_bytes(internal), Tx.to_bytes(t))
        return drop.parity(q)

# The 32-octet x-only BIP341 output key of an x-only internal key, with no script tree (BIP86) or a Merkle root.
def taproot.output_key(+internal: List<&2, Nat>, +root: Maybe<&2, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    t : Result<&1, &1, U32 & String, List<&2, Nat>> <- taproot.tweak(internal, root)
    output.go(internal, t)

def seckey.go(+k: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  match r:
    case Fail{e}:
      fail.l(e)
    case Done{+t}:
      seckey.tweak.b(Tx.to_bytes(k), Tx.to_bytes(t))

def seckey.x(+k: List<&2, Nat>, +root: Maybe<&2, List<&2, Nat>>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  match r:
    case Fail{e}:
      fail.l(e)
    case Done{+x}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        t : Result<&1, &1, U32 & String, List<&2, Nat>> <- taproot.tweak(x, root)
        seckey.go(k, t)

# The secret key that signs for taproot.output_key of this key's x-only key and the same root (the key path).
def taproot.seckey(+k: List<&2, Nat>, +root: Maybe<&2, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    x : Result<&1, &1, U32 & String, List<&2, Nat>> <- xonly.b(Tx.to_bytes(k))
    seckey.x(k, root, x)

def compressed(k: List<&2, Nat>) -> Bool:
  match k:
    case Nil{}:
      False{}
    case Con{+p, +x}:
      Bool.and(Bool.or(Nat.is_eq(p, 2n), Nat.is_eq(p, 3n)), Nat.is_eq(Tx.len(x), 32n))

def p2wpkh.of(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, Addr.Script>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+h}:
      Done{Addr.P2WPKH{h}}

def p2wpkh.go(+pub: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, Addr.Script>):
  do IO<Result<&1, &1, U32 & String, Addr.Script>>:
    h : Result<&1, &1, U32 & String, List<&2, Nat>> <- hash160.b(Tx.to_bytes(pub))
    return p2wpkh.of(h)

def fail.s(+why: String) -> IO(Result<&1, &1, U32 & String, Addr.Script>):
  do IO<Result<&1, &1, U32 & String, Addr.Script>>:
    return Fail{(22, why)}

# The P2WPKH scriptPubKey of a 33-octet compressed public key (BIP84 receive and change keys).
def p2wpkh.script(+pub: List<&2, Nat>) -> IO(Result<&1, &1, U32 & String, Addr.Script>):
  Bool.pick(IO(Result<&1, &1, U32 & String, Addr.Script>), compressed(pub), p2wpkh.go(pub), fail.s("p2wpkh: the public key must be 33 octets, compressed"))

def p2tr.of(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, Addr.Script>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+q}:
      Done{Addr.P2TR{q}}

# The P2TR scriptPubKey of an x-only internal key and an optional Merkle root; BIP86 keys have no root.
def p2tr.script(+internal: List<&2, Nat>, +root: Maybe<&2, List<&2, Nat>>) -> IO(Result<&1, &1, U32 & String, Addr.Script>):
  do IO<Result<&1, &1, U32 & String, Addr.Script>>:
    q : Result<&1, &1, U32 & String, List<&2, Nat>> <- taproot.output_key(internal, root)
    return p2tr.of(q)
