import Base
import ./bitcoin.bend as Btc
import ./tx.bend as T
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import ./sighash.bend as Sig
import ./psbt.bend as Psbt
import ./address.bend as Addr
import ./bip32.bend as Bip32
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp
import bend-kit-bech32@0.1.0.1/bech32.bend as B32

def ok(ok: Bool, +name: String, +got: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok " ++ name)
    case False{}:
      IO.die(Unit, 1, name ++ " gave " ++ got)

def hex.of(m: Maybe<&1, Bytes.Bytes>) -> Bytes.Bytes:
  match m:
    case None{}:
      Bytes.new(0)
    case Some{b}:
      b

def octs(+h: String) -> List<&2, Nat>:
  T.of_bytes(hex.of(Bytes.from_hex(h)))

def again(m: Maybe<&2, T.Tx>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+tx}:
      Bytes.to_hex(T.serialize.bytes(tx))

def shown(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> String:
  match r:
    case Fail{(+c, why)}:
      "fail " ++ why
    case Done{(+n, a)}:
      Bytes.to_hex(Bytes.Bytes{n, a})

def same(+name: String, +want: String, +got: String) -> IO(Unit):
  ok(String.eq(got, want), name, got)

def hashes(m: Maybe<&2, T.Tx>, +name: String, +txid: String, +wtxid: String) -> IO(Unit):
  match m:
    case None{}:
      IO.die(Unit, 1, name ++ " did not parse")
    case Some{+tx}:
      do IO<Unit>:
        a : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.txid(tx)
        same(name ++ " txid", txid, shown(a))
        b : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.wtxid(tx)
        same(name ++ " wtxid", wtxid, shown(b))

# Each serialization parses and serializes back to itself; txid and wtxid match python-bitcoinlib.
def vector(+name: String, +h: String, +txid: String, +wtxid: String) -> IO(Unit):
  do IO<Unit>:
    ok(String.eq(again(T.parse(octs(h))), h), name ++ " round trip", again(T.parse(octs(h))))
    hashes(T.parse(octs(h)), name, txid, wtxid)

def rejects(+name: String, +h: String) -> IO(Unit):
  ok(String.eq(again(T.parse(octs(h))), "none"), "rejects " ++ name, again(T.parse(octs(h))))

def pieces.hex(ps: List<&2, Sig.Piece>) -> String:
  match ps:
    case Nil{}:
      ""
    case Con{Sig.Raw{+xs}, t}:
      Bytes.to_hex(T.to_bytes(xs)) ++ "|" ++ pieces.hex(t)
    case Con{Sig.Hashed{+xs}, t}:
      "#" ++ pieces.hex(t)
    case Con{Sig.Hashed2{+xs}, t}:
      "##" ++ pieces.hex(t)

def sig.shown(m: Maybe<&2, List<&2, Sig.Piece>>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+ps}:
      pieces.hex(ps)

def tx.of(m: Maybe<&2, T.Tx>) -> T.Tx:
  match m:
    case None{}:
      T.Tx{0n, Nil{}, Nil{}, 0n}
    case Some{+tx}:
      tx

def sig143(+name: String, +h: String, +i: Nat, +sc: String, +a: T.Sats, +t: Nat, +want: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip143(tx.of(T.parse(octs(h))), i, octs(sc), a, t)
    same(name, want, shown(r))

def sig341(+name: String, +tx: T.Tx, +prevs: List<&2, T.TxOut>, +i: Nat, +t: Nat, +want: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip341(tx, i, prevs, t, None{})
    same(name, want, shown(r))

def refuses(+name: String, +m: Maybe<&2, List<&2, Sig.Piece>>) -> IO(Unit):
  ok(String.eq(sig.shown(m), "none"), "refuses " ++ name, sig.shown(m))

def prevs() -> List<&2, T.TxOut>:
  [T.TxOut{T.Sats{0n, 420000000n}, octs("512053a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dda343")}, T.TxOut{T.Sats{0n, 462000000n}, octs("5120147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f3ea3")}, T.TxOut{T.Sats{0n, 294000000n}, octs("76a914751e76e8199196d454941c45d1b3a323f1433bd688ac")}, T.TxOut{T.Sats{0n, 504000000n}, octs("5120e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5450e")}, T.TxOut{T.Sats{0n, 630000000n}, octs("512091b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc21783605")}, T.TxOut{T.Sats{0n, 378000000n}, octs("00147dd65592d0ab2fe0d0257d571abf032cd9db93dc")}, T.TxOut{T.Sats{0n, 672000000n}, octs("512075169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907b831")}, T.TxOut{T.Sats{0n, 546000000n}, octs("5120712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b17df5")}, T.TxOut{T.Sats{0n, 588000000n}, octs("512077e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050ab220")}]

def taptx() -> T.Tx:
  tx.of(T.parse(octs("02000000097de20cbff686da83a54981d2b9bab3586f4ca7e48f57f5b55963115f3b334e9c010000000000000000d7b7cab57b1393ace2d064f4d4a2cb8af6def61273e127517d44759b6dafdd990000000000fffffffff8e1f583384333689228c5d28eac13366be082dc57441760d957275419a418420000000000fffffffff0689180aa63b30cb162a73c6d2a38b7eeda2a83ece74310fda0843ad604853b0100000000feffffffaa5202bdf6d8ccd2ee0f0202afbbb7461d9264a25e5bfd3c5a52ee1239e0ba6c0000000000feffffff956149bdc66faa968eb2be2d2faa29718acbfe3941215893a2a3446d32acd050000000000000000000e664b9773b88c09c32cb70a2a3e4da0ced63b7ba3b22f848531bbb1d5d5f4c94010000000000000000e9aa6b8e6c9de67619e6a3924ae25696bb7b694bb677a632a74ef7eadfd4eabf0000000000ffffffffa778eb6a263dc090464cd125c466b5a99667720b1c110468831d058aa1b82af10100000000ffffffff0200ca9a3b000000001976a91406afd46bcdfd22ef94ac122aa11f241244a37ecc88ac807840cb0000000020ac9a87f5594be208f8532db38cff670c450ed2fea8fcdefcc9a663f78bab962b0065cd1d")))

def psbt.again(m: Maybe<&2, Psbt.Psbt>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+p}:
      Psbt.serialize.base64(p)

# A valid PSBT parses, and serializes back to the same base64.
def psbt.valid(+name: String, +s: String) -> IO(Unit):
  ok(String.eq(psbt.again(Psbt.parse.base64(s)), s), "psbt " ++ name, psbt.again(Psbt.parse.base64(s)))

def psbt.invalid(+name: String, +h: String) -> IO(Unit):
  ok(String.eq(psbt.again(Psbt.parse(octs(h))), "none"), "psbt rejects " ++ name, psbt.again(Psbt.parse(octs(h))))

def hexs(+xs: List<&2, Nat>) -> String:
  Bytes.to_hex(T.to_bytes(xs))

def m.hex(m: Maybe<&2, List<&2, Nat>>) -> String:
  match m:
    case None{}:
      "-"
    case Some{+x}:
      hexs(x)

def m.len(m: Maybe<&2, List<&2, Nat>>) -> String:
  match m:
    case None{}:
      "-"
    case Some{+x}:
      Nat.show(T.len(x))

def m.nat(m: Maybe<&2, Nat>) -> String:
  match m:
    case None{}:
      "-"
    case Some{+x}:
      Nat.show(x)

def wu.show(m: Maybe<&2, T.TxOut>) -> String:
  match m:
    case None{}:
      "-"
    case Some{T.TxOut{T.Sats{+hi, +lo}, +s}}:
      Nat.show(hi) ++ ":" ++ Nat.show(lo) ++ ":" ++ hexs(s)

def path.show(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{+x, Nil{}}:
      Nat.show(x)
    case Con{+x, t}:
      Nat.show(x) ++ "/" ++ path.show(t)

def der1(ds: List<&2, Psbt.Derivation>) -> String:
  match ds:
    case Nil{}:
      "-"
    case Con{Psbt.Derivation{+pk, Psbt.Origin{+fp, +p}}, t}:
      hexs(fp) ++ "@" ++ path.show(p)

def tder1(ds: List<&2, Psbt.TapDerivation>) -> String:
  match ds:
    case Nil{}:
      "-"
    case Con{Psbt.TapDerivation{+xo, +hs, Psbt.Origin{+fp, +p}}, t}:
      Nat.show(T.count(List<&2, Nat>, hs)) ++ "#" ++ hexs(fp) ++ "@" ++ path.show(p)

def in.show(+m: List<&2, Psbt.Entry>) -> String:
  "wu=" ++ wu.show(Psbt.in.witness_utxo(m)) ++ ",ps=" ++ Nat.show(T.count(Psbt.PartialSig, Psbt.in.partial_sigs(m))) ++ ",sh=" ++ m.nat(Psbt.in.sighash_type(m))
    ++ ",d=" ++ Nat.show(T.count(Psbt.Derivation, Psbt.in.bip32_derivations(m))) ++ ",d1=" ++ der1(Psbt.in.bip32_derivations(m))
    ++ ",ik=" ++ m.hex(Psbt.in.tap_internal_key(m)) ++ ",ks=" ++ m.len(Psbt.in.tap_key_sig(m))
    ++ ",td=" ++ Nat.show(T.count(Psbt.TapDerivation, Psbt.in.tap_bip32_derivations(m))) ++ ",td1=" ++ tder1(Psbt.in.tap_bip32_derivations(m))

def out.show(+m: List<&2, Psbt.Entry>) -> String:
  "od=" ++ Nat.show(T.count(Psbt.Derivation, Psbt.out.bip32_derivations(m))) ++ ",od1=" ++ der1(Psbt.out.bip32_derivations(m))
    ++ ",oik=" ++ m.hex(Psbt.out.tap_internal_key(m))
    ++ ",otd=" ++ Nat.show(T.count(Psbt.TapDerivation, Psbt.out.tap_bip32_derivations(m))) ++ ",otd1=" ++ tder1(Psbt.out.tap_bip32_derivations(m))

def ins.show(ms: List<&2, List<&2, Psbt.Entry>>) -> String:
  match ms:
    case Nil{}:
      ""
    case Con{+m, Nil{}}:
      in.show(m)
    case Con{+m, t}:
      in.show(m) ++ ";" ++ ins.show(t)

def outs.show(ms: List<&2, List<&2, Psbt.Entry>>) -> String:
  match ms:
    case Nil{}:
      ""
    case Con{+m, Nil{}}:
      out.show(m)
    case Con{+m, t}:
      out.show(m) ++ ";" ++ outs.show(t)

def fields.of(m: Maybe<&2, Psbt.Psbt>) -> String:
  match m:
    case None{}:
      "none"
    case Some{Psbt.Psbt{+g, +ins, +outs}}:
      ins.show(ins) ++ "|" ++ outs.show(outs)

# The typed getters agree with an independent reading of each map.
def psbt.fields(+name: String, +h: String, +want: String) -> IO(Unit):
  ok(String.eq(fields.of(Psbt.parse(octs(h))), want), "psbt fields " ++ name, fields.of(Psbt.parse(octs(h))))

def signed.at(m: Maybe<&2, List<&2, Psbt.Entry>>, +p: Psbt.Psbt) -> Maybe<&2, Psbt.Psbt>:
  match m:
    case None{}:
      None{}
    case Some{+m0}:
      Psbt.parse(Psbt.serialize(Psbt.with_input(p, 0n, Psbt.in.add_tap_key_sig(m0, Sig.zeros(64n)))))

def signed(m: Maybe<&2, Psbt.Psbt>) -> Maybe<&2, Psbt.Psbt>:
  match m:
    case None{}:
      None{}
    case Some{+p}:
      signed.at(Psbt.input(p, 0n), p)

# Adding a key path signature keeps the PSBT valid, and the getter reads it back.
def psbt.sign(+h: String, +want: String) -> IO(Unit):
  ok(String.eq(fields.of(signed(Psbt.parse(octs(h)))), want), "psbt add tap key sig", fields.of(signed(Psbt.parse(octs(h)))))

def wit.show(m: Maybe<&2, Addr.Witness>) -> String:
  match m:
    case None{}:
      "none"
    case Some{Addr.Witness{+v, +p}}:
      hexs(Addr.segwit.script(v, p))

def wit.again(+n: Addr.Network, m: Maybe<&2, Addr.Witness>) -> String:
  match m:
    case None{}:
      "none"
    case Some{Addr.Witness{+v, +p}}:
      Addr.segwit.encode(n, v, p)

# A valid address decodes to its scriptPubKey and encodes back in lowercase.
def seg.valid(+a: String, +n: Addr.Network, +want: String) -> IO(Unit):
  do IO<Unit>:
    ok(String.eq(wit.show(Addr.segwit.decode(n, a)), want), "segwit " ++ a, wit.show(Addr.segwit.decode(n, a)))
    ok(String.eq(wit.again(n, Addr.segwit.decode(n, a)), B32.lower(a)), "segwit again " ++ a, wit.again(n, Addr.segwit.decode(n, a)))

def seg.invalid(+a: String) -> IO(Unit):
  ok(Bool.and(String.eq(wit.show(Addr.segwit.decode(Addr.Main{}, a)), "none"), String.eq(wit.show(Addr.segwit.decode(Addr.Test{}, a)), "none")),
    "segwit rejects " ++ a, wit.show(Addr.segwit.decode(Addr.Main{}, a)) ++ " " ++ wit.show(Addr.segwit.decode(Addr.Test{}, a)))

def check.show(m: Maybe<&2, Addr.Check>) -> String:
  match m:
    case None{}:
      "none"
    case Some{Addr.Check{+h, +c}}:
      hexs(h) ++ ":" ++ hexs(c)

# A P2PKH address decodes on its network, encodes back, and fails on the other network.
def p2pkh.case(+a: String, +n: Addr.Network, +other: Addr.Network, +h: String, +c: String) -> IO(Unit):
  do IO<Unit>:
    ok(String.eq(check.show(Addr.p2pkh.decode(n, a)), h ++ ":" ++ c), "p2pkh " ++ a, check.show(Addr.p2pkh.decode(n, a)))
    ok(String.eq(Addr.p2pkh.encode(n, octs(h), octs(c)), a), "p2pkh encode " ++ a, Addr.p2pkh.encode(n, octs(h), octs(c)))
    ok(String.eq(check.show(Addr.p2pkh.decode(other, a)), "none"), "p2pkh other network " ++ a, check.show(Addr.p2pkh.decode(other, a)))

def text.of(r: Result<&1, &1, U32 & String, String>) -> String:
  match r:
    case Fail{(+c, why)}:
      "fail " ++ why
    case Done{+s}:
      s

def script.show(m: Maybe<&2, Addr.Script>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+s}:
      hexs(Addr.script(s))

def key.show(m: Maybe<&2, List<&2, Nat>>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+k}:
      hexs(k)

# An address renders from its script and reads back to it; a wrong checksum is refused.
def addr.case(+n: Addr.Network, +s: Addr.Script, +a: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, String> <- Btc.address(n, s)
    same("address " ++ a, a, text.of(r))
    m : Maybe<&2, Addr.Script> <- Btc.address.script(n, a)
    same("address script " ++ a, hexs(Addr.script(s)), script.show(m))

def addr.bad(+n: Addr.Network, +a: String) -> IO(Unit):
  do IO<Unit>:
    m : Maybe<&2, Addr.Script> <- Btc.address.script(n, a)
    same("address rejects " ++ a, "none", script.show(m))

def wif.case(+n: Addr.Network, +k: String, +w: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, String> <- Btc.wif.encode(n, octs(k))
    same("wif " ++ w, w, text.of(r))
    m : Maybe<&2, List<&2, Nat>> <- Btc.wif.decode(n, w)
    same("wif decode " ++ w, k, key.show(m))

def seed.show(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> String:
  match r:
    case Fail{(+c, why)}:
      "fail " ++ why
    case Done{b}:
      hexs(T.of_bytes(b))

# A BIP39 vector: entropy to mnemonic, mnemonic back to entropy, and the seed with passphrase TREZOR.
def bip39.case(+ent: String, +words: String, +seed: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, String> <- Btc.mnemonic(octs(ent))
    same("bip39 mnemonic " ++ ent, words, text.of(r))
    m : Maybe<&2, List<&2, Nat>> <- Btc.mnemonic.check(words)
    same("bip39 check " ++ ent, ent, key.show(m))
    s : Result<&1, &1, U32 & String, Bytes.Bytes> <- Btc.mnemonic.seed(words, "TREZOR")
    same("bip39 seed " ++ ent, seed, seed.show(s))

def bip39.bad(+words: String) -> IO(Unit):
  do IO<Unit>:
    m : Maybe<&2, List<&2, Nat>> <- Btc.mnemonic.check(words)
    same("bip39 rejects " ++ words, "none", key.show(m))
 
def ext.show(m: Maybe<&2, Bip32.Ext>) -> IO(String):
  match m:
    case None{}:
      do IO<String>:
        return "none"
    case Some{+e}:
      do IO<String>:
        r : Result<&1, &1, U32 & String, String> <- Btc.ext.encode(e)
        return text.of(r)

# An extended key decodes and encodes back to the same text.
def ext.case(+s: String) -> IO(Unit):
  do IO<Unit>:
    m : Maybe<&2, Bip32.Ext> <- Btc.ext.decode(s)
    t : String <- ext.show(m)
    same("bip32 key " ++ s, s, t)

def ext.bad(+s: String) -> IO(Unit):
  do IO<Unit>:
    m : Maybe<&2, Bip32.Ext> <- Btc.ext.decode(s)
    t : String <- ext.show(m)
    same("bip32 rejects " ++ s, "none", t)

def bpath.show(m: Maybe<&2, List<&2, Bip32.Step>>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+p}:
      Bip32.path.show(p)

def master.text(r: Result<&1, &1, U32 & String, Bip32.Ext>) -> IO(String):
  match r:
    case Fail{(+c, why)}:
      do IO<String>:
        return "fail " ++ why
    case Done{+e}:
      do IO<String>:
        s : Result<&1, &1, U32 & String, String> <- Btc.ext.encode(e)
        return text.of(s)

def master.case(+seed: String, +want: String) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, Bip32.Ext> <- Btc.master(Addr.Main{}, octs(seed))
    t : String <- master.text(r)
    same("bip32 master " ++ seed, want, t)

def ext.text(r: Result<&1, &1, U32 & String, Bip32.Ext>) -> IO(String):
  match r:
    case Fail{(+c, why)}:
      do IO<String>:
        return "fail " ++ why
    case Done{+e}:
      do IO<String>:
        s : Result<&1, &1, U32 & String, String> <- Btc.ext.encode(e)
        return text.of(s)

def ext.pub.text(r: Result<&1, &1, U32 & String, Bip32.Ext>) -> IO(String):
  match r:
    case Fail{(+c, why)}:
      do IO<String>:
        return "fail " ++ why
    case Done{+e}:
      do IO<String>:
        n : Result<&1, &1, U32 & String, Bip32.Ext> <- Btc.neuter(e)
        ext.text(n)

def path.of(m: Maybe<&2, List<&2, Bip32.Step>>) -> List<&2, Bip32.Step>:
  match m:
    case None{}:
      Nil{}
    case Some{+p}:
      p

def derive.from(p: List<&2, Bip32.Step>, r: Result<&1, &1, U32 & String, Bip32.Ext>) -> IO(Result<&1, &1, U32 & String, Bip32.Ext>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, Bip32.Ext>>:
        return Fail{e}
    case Done{+e}:
      Btc.derive(p, e)

# A BIP32 vector key: derive the path from the seed, then compare the xprv and the xpub.
def derive.case(+seed: String, +path: String, +prv: String, +pub: String) -> IO(Unit):
  do IO<Unit>:
    m : Result<&1, &1, U32 & String, Bip32.Ext> <- Btc.master(Addr.Main{}, octs(seed))
    r : Result<&1, &1, U32 & String, Bip32.Ext> <- derive.from(path.of(Bip32.path.read(path)), m)
    a : String <- ext.text(r)
    same("bip32 derive prv " ++ path, prv, a)
    r2 : Result<&1, &1, U32 & String, Bip32.Ext> <- Btc.master(Addr.Main{}, octs(seed))
    r3 : Result<&1, &1, U32 & String, Bip32.Ext> <- derive.from(path.of(Bip32.path.read(path)), r2)
    b : String <- ext.pub.text(r3)
    same("bip32 derive pub " ++ path, pub, b)

def ckd.from(+i: Nat, m: Maybe<&2, Bip32.Ext>) -> IO(Result<&1, &1, U32 & String, Bip32.Ext>):
  match m:
    case None{}:
      do IO<Result<&1, &1, U32 & String, Bip32.Ext>>:
        return Fail{(22, "parent did not decode")}
    case Some{+e}:
      Btc.ckd(e, i, False{})

# CKDpub: the child xpub from the parent xpub alone.
def pubckd.case(+parent: String, +i: Nat, +child: String) -> IO(Unit):
  do IO<Unit>:
    m : Maybe<&2, Bip32.Ext> <- Btc.ext.decode(parent)
    r : Result<&1, &1, U32 & String, Bip32.Ext> <- ckd.from(i, m)
    a : String <- ext.text(r)
    same("bip32 ckd pub " ++ child, child, a)

def rl.hex(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> String:
  match r:
    case Fail{(+c, why)}:
      "fail " ++ why
    case Done{+x}:
      hexs(x)

def rs.addr(r: Result<&1, &1, U32 & String, Addr.Script>) -> IO(String):
  match r:
    case Fail{(+c, why)}:
      do IO<String>:
        return "fail " ++ why
    case Done{+s}:
      do IO<String>:
        a : Result<&1, &1, U32 & String, String> <- Btc.address(Addr.Main{}, s)
        return text.of(a)

def root.of(+h: String) -> Maybe<&2, List<&2, Nat>>:
  Bool.pick(Maybe<&2, List<&2, Nat>>, String.eq(h, ""), None{}, Some{octs(h)})

# A BIP341 scriptPubKey vector: the tweak, the output key, and the address of an internal key and root.
def tap.case(+internal: String, +root: String, +tweak: String, +q: String, +addr: String) -> IO(Unit):
  do IO<Unit>:
    t : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.taproot.tweak(octs(internal), root.of(root))
    same("taptweak " ++ internal, tweak, rl.hex(t))
    k : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.taproot.output_key(octs(internal), root.of(root))
    same("taproot output key " ++ internal, q, rl.hex(k))
    s : Result<&1, &1, U32 & String, Addr.Script> <- Btc.p2tr.script(octs(internal), root.of(root))
    a : String <- rs.addr(s)
    same("taproot address " ++ internal, addr, a)

def schnorr.b(k: Bytes.Bytes, m: Bytes.Bytes, z: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+kn, ka} = k
  Bytes.Bytes{+mn, ma} = m
  Bytes.Bytes{+an, aa} = z
  Secp.schnorr.sign.words(kn, ka, mn, ma, an, aa)

def schnorr.of(k: Result<&1, &1, U32 & String, List<&2, Nat>>, h: Result<&1, &1, U32 & String, U32 & Array<U32>>, +t: Nat) -> IO(String):
  match k h:
    case Done{+key} Done{(+n, a)}:
      do IO<String>:
        s : Result<&1, &1, U32 & String, U32 & Array<U32>> <- schnorr.b(T.to_bytes(key), Bytes.Bytes{n, a}, T.to_bytes(Addr.zeros(32n)))
        return shown(s) ++ Bool.pick(String, Nat.is_eq(t, 0n), "", hexs([t]))
    case _ _:
      do IO<String>:
        return "fail"

# A BIP341 key path vector: the tweaked secret key, then its signature over the sighash with zero aux randomness.
def tapsign.case(+i: Nat, +priv: String, +root: String, +t: Nat, +tweaked: String, +wit: String) -> IO(Unit):
  do IO<Unit>:
    k : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.taproot.seckey(octs(priv), root.of(root))
    same("taproot seckey " ++ priv, tweaked, rl.hex(k))
    h : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip341(taptx(), i, prevs(), t, None{})
    k2 : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.taproot.seckey(octs(priv), root.of(root))
    w : String <- schnorr.of(k2, h, t)
    same("taproot key path signature " ++ priv, wit, w)

def seed.master(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(Result<&1, &1, U32 & String, Bip32.Ext>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, Bip32.Ext>>:
        return Fail{e}
    case Done{b}:
      Btc.master(Addr.Main{}, T.of_bytes(b))

def pub.of(r: Result<&1, &1, U32 & String, Bip32.Ext>) -> Result<&1, &1, U32 & String, List<&2, Nat>>:
  match r:
    case Done{Bip32.Ext{+v, +d, +fp, +c, +cc, Bip32.Public{+p}}}:
      Done{p}
    case _:
      Fail{(22, "no public key")}

def ext.pubkey(r: Result<&1, &1, U32 & String, Bip32.Ext>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        return Fail{e}
    case Done{+e}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        n : Result<&1, &1, U32 & String, Bip32.Ext> <- Btc.neuter(e)
        return pub.of(n)

# The public key at a path below the BIP84/BIP86 test mnemonic.
def wallet.pub(+path: String) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
    s : Result<&1, &1, U32 & String, Bytes.Bytes> <- Btc.mnemonic.seed("abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about", "")
    m : Result<&1, &1, U32 & String, Bip32.Ext> <- seed.master(s)
    r : Result<&1, &1, U32 & String, Bip32.Ext> <- derive.from(path.of(Bip32.path.read(path)), m)
    ext.pubkey(r)

def wpkh.addr(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> IO(String):
  match r:
    case Fail{(+c, why)}:
      do IO<String>:
        return "fail " ++ why
    case Done{+p}:
      do IO<String>:
        s : Result<&1, &1, U32 & String, Addr.Script> <- Btc.p2wpkh.script(p)
        rs.addr(s)

# BIP84: mnemonic to the P2WPKH address of a path.
def bip84.case(+path: String, +pub: String, +addr: String) -> IO(Unit):
  do IO<Unit>:
    p : Result<&1, &1, U32 & String, List<&2, Nat>> <- wallet.pub(path)
    same("bip84 pubkey " ++ path, pub, rl.hex(p))
    p2 : Result<&1, &1, U32 & String, List<&2, Nat>> <- wallet.pub(path)
    a : String <- wpkh.addr(p2)
    same("bip84 address " ++ path, addr, a)

def xonly.of(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> Result<&1, &1, U32 & String, List<&2, Nat>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{+p}:
      Done{List.drop(&2, Nat, p, 1n)}

def tr.addr(r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> IO(String):
  match r:
    case Fail{(+c, why)}:
      do IO<String>:
        return "fail " ++ why
    case Done{+x}:
      do IO<String>:
        q : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.taproot.output_key(x, None{})
        s : Result<&1, &1, U32 & String, Addr.Script> <- Btc.p2tr.script(x, None{})
        a : String <- rs.addr(s)
        return rl.hex(q) ++ " " ++ a

# BIP86: mnemonic to the internal key, output key, and P2TR address of a path.
def bip86.case(+path: String, +internal: String, +q: String, +addr: String) -> IO(Unit):
  do IO<Unit>:
    p : Result<&1, &1, U32 & String, List<&2, Nat>> <- wallet.pub(path)
    same("bip86 internal key " ++ path, internal, rl.hex(xonly.of(p)))
    p2 : Result<&1, &1, U32 & String, List<&2, Nat>> <- wallet.pub(path)
    a : String <- tr.addr(xonly.of(p2))
    same("bip86 output key and address " ++ path, q ++ " " ++ addr, a)

def psbt.or(m: Maybe<&2, Psbt.Psbt>) -> Psbt.Psbt:
  match m:
    case None{}:
      Psbt.Psbt{Nil{}, Nil{}, Nil{}}
    case Some{+p}:
      p

def map.or(m: Maybe<&2, List<&2, Psbt.Entry>>) -> List<&2, Psbt.Entry>:
  match m:
    case None{}:
      Nil{}
    case Some{+x}:
      x

def extract.m(m: Maybe<&2, Psbt.Psbt>) -> Maybe<&2, T.Tx>:
  match m:
    case None{}:
      None{}
    case Some{+p}:
      Psbt.extract(p)

def tx.hex(m: Maybe<&2, T.Tx>) -> String:
  match m:
    case None{}:
      "none"
    case Some{+tx}:
      Bytes.to_hex(T.serialize.bytes(tx))

def ecdsa.b(k: Bytes.Bytes, h: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+kn, ka} = k
  Bytes.Bytes{+hn, ha} = h
  Secp.ecdsa.sign.words(kn, ka, hn, ha)

def der.of(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, U32 & Array<U32>>>:
        return Fail{e}
    case Done{(+n, a)}:
      Secp.ecdsa.der.words(n, a)

def sign.of(+key: List<&2, Nat>, h: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(Result<&1, &1, U32 & String, List<&2, Nat>>):
  match h:
    case Fail{e}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        return Fail{e}
    case Done{(+n, a)}:
      do IO<Result<&1, &1, U32 & String, List<&2, Nat>>>:
        c : Result<&1, &1, U32 & String, U32 & Array<U32>> <- ecdsa.b(T.to_bytes(key), Bytes.Bytes{n, a})
        d : Result<&1, &1, U32 & String, U32 & Array<U32>> <- der.of(c)
        return Btc.digest.octets(d)

def finish(+p: Psbt.Psbt, +i: Nat, +pub: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>) -> String:
  match r:
    case Fail{(+c, why)}:
      "fail " ++ why
    case Done{+der}:
      tx.hex(extract.m(Psbt.finalize(Psbt.with_input(p, i, Psbt.in.add_partial_sig(map.or(Psbt.input(p, i)), pub, T.cat(der, [1n]))))))

# A P2WPKH spend end to end: BIP143 sighash, ECDSA signature, partial signature, finalizer, extractor.
def p2wpkh.sign(+h: String, +key: String, +pub: String, +sc: String, +a: T.Sats, +want: String) -> IO(Unit):
  +p = psbt.or(Psbt.parse(octs(h)))
  do IO<Unit>:
    same("extract refuses an unsigned input", "none", tx.hex(Psbt.extract(p)))
    s : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip143(tx.of(Psbt.tx(p)), 1n, octs(sc), a, 1n)
    r : Result<&1, &1, U32 & String, List<&2, Nat>> <- sign.of(octs(key), s)
    same("p2wpkh sign finalize extract", want, finish(p, 1n, octs(pub), r))

# The BIP174 extractor vector, before and after a finalizer that leaves final inputs alone.
def extract.case(+h: String, +want: String) -> IO(Unit):
  +p = psbt.or(Psbt.parse(octs(h)))
  do IO<Unit>:
    same("bip174 extract", want, tx.hex(Psbt.extract(p)))
    same("bip174 finalize keeps final inputs", want, tx.hex(extract.m(Psbt.finalize(p))))

def finalize.bad(+h: String) -> IO(Unit):
  same("finalize refuses multisig partial signatures", "none", tx.hex(extract.m(Psbt.finalize(psbt.or(Psbt.parse(octs(h)))))))

def jp.master(r: Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(String):
  match r:
    case Fail{(+c, why)}:
      do IO<String>:
        return "fail " ++ why
    case Done{b}:
      do IO<String>:
        m : Result<&1, &1, U32 & String, Bip32.Ext> <- Btc.master(Addr.Main{}, T.of_bytes(b))
        master.text(m)

# A BIP39 Japanese vector (bip32JP test_JP_BIP39.json): NFKD of the mnemonic and passphrase, the seed, and the BIP32 root key.
def jp.case(+name: String, +words: String, +pass: String, +seed: String, +xprv: String) -> IO(Unit):
  do IO<Unit>:
    s : Result<&1, &1, U32 & String, Bytes.Bytes> <- Btc.mnemonic.seed(words, pass)
    same("bip39 japanese seed " ++ name, seed, seed.show(s))
    s2 : Result<&1, &1, U32 & String, Bytes.Bytes> <- Btc.mnemonic.seed(words, pass)
    x : String <- jp.master(s2)
    same("bip39 japanese xprv " ++ name, xprv, x)

def main() -> IO(Unit):
  do IO<Unit>:
    vector("block 170 coinbase spend", "0100000001c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac00000000", "169e1e83e930853391bc6f35f605c6754cfead57cf8387639d3b4096c54f18f4", "169e1e83e930853391bc6f35f605c6754cfead57cf8387639d3b4096c54f18f4")
    vector("bip143 native p2wpkh", "01000000000102fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f00000000494830450221008b9d1dc26ba6a9cb62127b02742fa9d754cd3bebf337f7a55d114c8e5cdd30be022040529b194ba3f9281a99f2b1c0a19c0489bc22ede944ccf4ecbab4cc618ef3ed01eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac000247304402203609e17b84f6a7d30c80bfa610b5b4542f32a8a0d5447a12fb1366d7f01cc44a0220573a954c4518331561406f90300e8f3358f51928d43c212a8caed02de67eebee0121025476c2e83188368da1ff3e292e7acafcdb3566bb0ad253f62fc70f07aeeb635711000000", "09462d604a3102fae083ada369c795855a28db4bdd3d05358a361cf32a1a15e8", "b1f7e567184d573f9b5dce526b9feec80c077756d2226fd2a6fbe7e5c9e7ad2e")
    rejects("trailing octet", "0100000001c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac0000000000")
    rejects("truncated", "0100000001c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac000000")
    rejects("empty", "")
    rejects("zero inputs", "01000000000000000000")
    rejects("non-minimal input count", "01000000fd0100c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac00000000")
    rejects("segwit marker with empty witnesses", "01000000000101c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac0000000000")
    rejects("nine-octet size", "01000000ff0100000000000000c997a5e56e104102fa209c6a852dd90660a20b2d9c352423edce25857fcd3704000000004847304402204e45e16932b8af514961a1d3a1a25fdf3f4f7732e9d624c6c61548ab5fb8cd410220181522ec8eca07de4860a4acdd12909d831cc56cbbac4622082221a8768d1d0901ffffffff0200ca9a3b00000000434104ae1a62fe09c5f51b13905f07f06b99a2f7159b2225f374cd378d71302fa28414e7aab37397f554a7df5f142c21c1b7303b8a0626f1baded5c72a704f7e6cd84cac00286bee0000000043410411db93e1dcdb8a016b49840f8c53bc1eb68a382e97b1482ecad7b148a6909a5cb2e0eaddfb84ccf9744464f82e160bfa9b8b64f9d4c03f999b8643f656b412a3ac00000000")
    sig143("bip143 native p2wpkh sighash", "0100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f0000000000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac11000000", 1n, "76a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac", T.Sats{0n, 600000000n}, 1n, "c37af31116d1b27caf68aae9e3ac82f1477929014d5b917657d0eb49478cb670")
    sig341("bip341 key path input 0 type 3", taptx(), prevs(), 0n, 3n, "2514a6272f85cfa0f45eb907fcb0d121b808ed37c6ea160a5a9046ed5526d555")
    sig341("bip341 key path input 1 type 131", taptx(), prevs(), 1n, 131n, "325a644af47e8a5a2591cda0ab0723978537318f10e6a63d4eed783b96a71a4d")
    sig341("bip341 key path input 3 type 1", taptx(), prevs(), 3n, 1n, "bf013ea93474aa67815b1b6cc441d23b64fa310911d991e713cd34c7f5d46669")
    sig341("bip341 key path input 4 type 0", taptx(), prevs(), 4n, 0n, "4f900a0bae3f1446fd48490c2958b5a023228f01661cda3496a11da502a7f7ef")
    sig341("bip341 key path input 6 type 2", taptx(), prevs(), 6n, 2n, "15f25c298eb5cdc7eb1d638dd2d45c97c4c59dcaec6679cfc16ad84f30876b85")
    sig341("bip341 key path input 7 type 130", taptx(), prevs(), 7n, 130n, "cd292de50313804dabe4685e83f923d2969577191a3e1d2882220dca88cbeb10")
    sig341("bip341 key path input 8 type 129", taptx(), prevs(), 8n, 129n, "cccb739eca6c13a8a89e6e5cd317ffe55669bbda23f2fd37b0f18755e008edd2")
    refuses("bip143 single without output", Sig.bip143(tx.of(T.parse(octs("0100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f0000000000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac11000000"))), 2n, octs("76a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac"), T.Sats{0n, 1n}, 3n))
    refuses("bip341 type 4", Sig.bip341(taptx(), 0n, prevs(), 4n, None{}))
    refuses("bip341 short prevouts", Sig.bip341(taptx(), 0n, Nil{}, 0n, None{}))
    refuses("bip341 annex without 0x50", Sig.bip341(taptx(), 0n, prevs(), 0n, Some{[0n]}))
    psbt.valid("PSBT with one P2PKH input. Outputs are empty", "cHNidP8BAHUCAAAAASaBcTce3/KF6Tet7qSze3gADAVmy7OtZGQXE8pCFxv2AAAAAAD+////AtPf9QUAAAAAGXapFNDFmQPFusKGh2DpD9UhpGZap2UgiKwA4fUFAAAAABepFDVF5uM7gyxHBQ8k0+65PJwDlIvHh7MuEwAAAQD9pQEBAAAAAAECiaPHHqtNIOA3G7ukzGmPopXJRjr6Ljl/hTPMti+VZ+UBAAAAFxYAFL4Y0VKpsBIDna89p95PUzSe7LmF/////4b4qkOnHf8USIk6UwpyN+9rRgi7st0tAXHmOuxqSJC0AQAAABcWABT+Pp7xp0XpdNkCxDVZQ6vLNL1TU/////8CAMLrCwAAAAAZdqkUhc/xCX/Z4Ai7NK9wnGIZeziXikiIrHL++E4sAAAAF6kUM5cluiHv1irHU6m80GfWx6ajnQWHAkcwRAIgJxK+IuAnDzlPVoMR3HyppolwuAJf3TskAinwf4pfOiQCIAGLONfc0xTnNMkna9b7QPZzMlvEuqFEyADS8vAtsnZcASED0uFWdJQbrUqZY3LLh+GFbTZSYG2YVi/jnF6efkE/IQUCSDBFAiEA0SuFLYXc2WHS9fSrZgZU327tzHlMDDPOXMMJ/7X85Y0CIGczio4OFyXBl/saiK9Z9R5E5CVbIBZ8hoQDHAXR8lkqASECI7cr7vCWXRC+B3jv7NYfysb3mk6haTkzgHNEZPhPKrMAAAAAAAAA")
    psbt.valid("PSBT with one P2PKH input and one P2SH-P2WPKH input. First input is si", "cHNidP8BAKACAAAAAqsJSaCMWvfEm4IS9Bfi8Vqz9cM9zxU4IagTn4d6W3vkAAAAAAD+////qwlJoIxa98SbghL0F+LxWrP1wz3PFTghqBOfh3pbe+QBAAAAAP7///8CYDvqCwAAAAAZdqkUdopAu9dAy+gdmI5x3ipNXHE5ax2IrI4kAAAAAAAAGXapFG9GILVT+glechue4O/p+gOcykWXiKwAAAAAAAEHakcwRAIgR1lmF5fAGwNrJZKJSGhiGDR9iYZLcZ4ff89X0eURZYcCIFMJ6r9Wqk2Ikf/REf3xM286KdqGbX+EhtdVRs7tr5MZASEDXNxh/HupccC1AaZGoqg7ECy0OIEhfKaC3Ibi1z+ogpIAAQEgAOH1BQAAAAAXqRQ1RebjO4MsRwUPJNPuuTycA5SLx4cBBBYAFIXRNTfy4mVAWjTbr6nj3aAfuCMIAAAA")
    psbt.valid("PSBT with one P2PKH input which has a non-final scriptSig and has a si", "cHNidP8BAHUCAAAAASaBcTce3/KF6Tet7qSze3gADAVmy7OtZGQXE8pCFxv2AAAAAAD+////AtPf9QUAAAAAGXapFNDFmQPFusKGh2DpD9UhpGZap2UgiKwA4fUFAAAAABepFDVF5uM7gyxHBQ8k0+65PJwDlIvHh7MuEwAAAQD9pQEBAAAAAAECiaPHHqtNIOA3G7ukzGmPopXJRjr6Ljl/hTPMti+VZ+UBAAAAFxYAFL4Y0VKpsBIDna89p95PUzSe7LmF/////4b4qkOnHf8USIk6UwpyN+9rRgi7st0tAXHmOuxqSJC0AQAAABcWABT+Pp7xp0XpdNkCxDVZQ6vLNL1TU/////8CAMLrCwAAAAAZdqkUhc/xCX/Z4Ai7NK9wnGIZeziXikiIrHL++E4sAAAAF6kUM5cluiHv1irHU6m80GfWx6ajnQWHAkcwRAIgJxK+IuAnDzlPVoMR3HyppolwuAJf3TskAinwf4pfOiQCIAGLONfc0xTnNMkna9b7QPZzMlvEuqFEyADS8vAtsnZcASED0uFWdJQbrUqZY3LLh+GFbTZSYG2YVi/jnF6efkE/IQUCSDBFAiEA0SuFLYXc2WHS9fSrZgZU327tzHlMDDPOXMMJ/7X85Y0CIGczio4OFyXBl/saiK9Z9R5E5CVbIBZ8hoQDHAXR8lkqASECI7cr7vCWXRC+B3jv7NYfysb3mk6haTkzgHNEZPhPKrMAAAAAAQMEAQAAAAAAAA==")
    psbt.valid("PSBT with one P2PKH input and one P2SH-P2WPKH input both with non-fina", "cHNidP8BAKACAAAAAqsJSaCMWvfEm4IS9Bfi8Vqz9cM9zxU4IagTn4d6W3vkAAAAAAD+////qwlJoIxa98SbghL0F+LxWrP1wz3PFTghqBOfh3pbe+QBAAAAAP7///8CYDvqCwAAAAAZdqkUdopAu9dAy+gdmI5x3ipNXHE5ax2IrI4kAAAAAAAAGXapFG9GILVT+glechue4O/p+gOcykWXiKwAAAAAAAEA3wIAAAABJoFxNx7f8oXpN63upLN7eAAMBWbLs61kZBcTykIXG/YAAAAAakcwRAIgcLIkUSPmv0dNYMW1DAQ9TGkaXSQ18Jo0p2YqncJReQoCIAEynKnazygL3zB0DsA5BCJCLIHLRYOUV663b8Eu3ZWzASECZX0RjTNXuOD0ws1G23s59tnDjZpwq8ubLeXcjb/kzjH+////AtPf9QUAAAAAGXapFNDFmQPFusKGh2DpD9UhpGZap2UgiKwA4fUFAAAAABepFDVF5uM7gyxHBQ8k0+65PJwDlIvHh7MuEwAAAQEgAOH1BQAAAAAXqRQ1RebjO4MsRwUPJNPuuTycA5SLx4cBBBYAFIXRNTfy4mVAWjTbr6nj3aAfuCMIACICAurVlmh8qAYEPtw94RbN8p1eklfBls0FXPaYyNAr8k6ZELSmumcAAACAAAAAgAIAAIAAIgIDlPYr6d8ZlSxVh3aK63aYBhrSxKJciU9H2MFitNchPQUQtKa6ZwAAAIABAACAAgAAgAA=")
    psbt.valid("PSBT with one P2SH-P2WSH input of a 2-of-2 multisig, redeemScript, wit", "cHNidP8BAFUCAAAAASeaIyOl37UfxF8iD6WLD8E+HjNCeSqF1+Ns1jM7XLw5AAAAAAD/////AaBa6gsAAAAAGXapFP/pwAYQl8w7Y28ssEYPpPxCfStFiKwAAAAAAAEBIJVe6gsAAAAAF6kUY0UgD2jRieGtwN8cTRbqjxTA2+uHIgIDsTQcy6doO2r08SOM1ul+cWfVafrEfx5I1HVBhENVvUZGMEMCIAQktY7/qqaU4VWepck7v9SokGQiQFXN8HC2dxRpRC0HAh9cjrD+plFtYLisszrWTt5g6Hhb+zqpS5m9+GFR25qaAQEEIgAgdx/RitRZZm3Unz1WTj28QvTIR3TjYK2haBao7UiNVoEBBUdSIQOxNBzLp2g7avTxI4zW6X5xZ9Vp+sR/HkjUdUGEQ1W9RiED3lXR4drIBeP4pYwfv5uUwC89uq/hJ/78pJlfJvggg71SriIGA7E0HMunaDtq9PEjjNbpfnFn1Wn6xH8eSNR1QYRDVb1GELSmumcAAACAAAAAgAQAAIAiBgPeVdHh2sgF4/iljB+/m5TALz26r+En/vykmV8m+CCDvRC0prpnAAAAgAAAAIAFAACAAAA=")
    psbt.valid("PSBT with one P2WSH input of a 2-of-2 multisig. witnessScript, keypath", "cHNidP8BAFICAAAAAZ38ZijCbFiZ/hvT3DOGZb/VXXraEPYiCXPfLTht7BJ2AQAAAAD/////AfA9zR0AAAAAFgAUezoAv9wU0neVwrdJAdCdpu8TNXkAAAAATwEENYfPAto/0AiAAAAAlwSLGtBEWx7IJ1UXcnyHtOTrwYogP/oPlMAVZr046QADUbdDiH7h1A3DKmBDck8tZFmztaTXPa7I+64EcvO8Q+IM2QxqT64AAIAAAACATwEENYfPAto/0AiAAAABuQRSQnE5zXjCz/JES+NTzVhgXj5RMoXlKLQH+uP2FzUD0wpel8itvFV9rCrZp+OcFyLrrGnmaLbyZnzB1nHIPKsM2QxqT64AAIABAACAAAEBKwBlzR0AAAAAIgAgLFSGEmxJeAeagU4TcV1l82RZ5NbMre0mbQUIZFuvpjIBBUdSIQKdoSzbWyNWkrkVNq/v5ckcOrlHPY5DtTODarRWKZyIcSEDNys0I07Xz5wf6l0F1EFVeSe+lUKxYusC4ass6AIkwAtSriIGAp2hLNtbI1aSuRU2r+/lyRw6uUc9jkO1M4NqtFYpnIhxENkMak+uAACAAAAAgAAAAAAiBgM3KzQjTtfPnB/qXQXUQVV5J76VQrFi6wLhqyzoAiTACxDZDGpPrgAAgAEAAIAAAAAAACICA57/H1R6HV+S36K6evaslxpL0DukpzSwMVaiVritOh75EO3kXMUAAACAAAAAgAEAAIAA")
    psbt.valid("PSBT with unknown types in the inputs.", "cHNidP8BAD8CAAAAAf//////////////////////////////////////////AAAAAAD/////AQAAAAAAAAAAA2oBAAAAAAAACvABAgMEBQYHCAkPAQIDBAUGBwgJCgsMDQ4PAAA=")
    psbt.valid("PSBT with `PSBT_GLOBAL_XPUB`.", "cHNidP8BAJ0BAAAAAnEOp2q0XFy2Q45gflnMA3YmmBgFrp4N/ZCJASq7C+U1AQAAAAD/////GQmU1qizyMgsy8+y+6QQaqBmObhyqNRHRlwNQliNbWcAAAAAAP////8CAOH1BQAAAAAZdqkUtrwsDuVlWoQ9ea/t0MzD991kNAmIrGBa9AUAAAAAFgAUEYjvjkzgRJ6qyPsUHL9aEXbmoIgAAAAATwEEiLIeA55TDKyAAAAAPbyKXJdp8DGxfnf+oVGGAyIaGP0Y8rmlTGyMGsdcvDUC8jBYSxVdHH8c1FEgplPEjWULQxtnxbLBPyfXFCA3wWkQJ1acUDEAAIAAAACAAAAAgAABAR8A4fUFAAAAABYAFDO5gvkbKPFgySC0q5XljOUN2jpKIgIDMJaA8zx9446mpHzU7NZvH1pJdHxv+4gI7QkDkkPjrVxHMEQCIC1wTO2DDFapCTRL10K2hS3M0QPpY7rpLTjnUlTSu0JFAiAthsQ3GV30bAztoITyopHD2i1kBw92v5uQsZXn7yj3cgEiBgMwloDzPH3jjqakfNTs1m8fWkl0fG/7iAjtCQOSQ+OtXBgnVpxQMQAAgAAAAIAAAACAAAAAAAEAAAAAAQEfAOH1BQAAAAAWABQ4j7lEMH63fvRRl9CwskXgefAR3iICAsd3Fh9z0LfHK57nveZQKT0T8JW8dlatH1Jdpf0uELEQRzBEAiBMsftfhpyULg4mEAV2ElQ5F5rojcqKncO6CPeVOYj6pgIgUh9JynkcJ9cOJzybFGFphZCTYeJb4nTqIA1+CIJ+UU0BIgYCx3cWH3PQt8crnue95lApPRPwlbx2Vq0fUl2l/S4QsRAYJ1acUDEAAIAAAACAAAAAgAAAAAAAAAAAAAAiAgLSDKUC7iiWhtIYFb1DqAY3sGmOH7zb5MrtRF9sGgqQ7xgnVpxQMQAAgAAAAIAAAACAAAAAAAQAAAAA")
    psbt.valid("PSBT with global unsigned tx that has 0 inputs and 0 outputs", "cHNidP8BAAoAAAAAAAAAAAAAAA==")
    psbt.valid("PSBT with 0 inputs", "cHNidP8BAEwCAAAAAALT3/UFAAAAABl2qRTQxZkDxbrChodg6Q/VIaRmWqdlIIisAOH1BQAAAAAXqRQ1RebjO4MsRwUPJNPuuTycA5SLx4ezLhMAAAAA")
    psbt.valid("A Witness UTXO is provided for a non-witness input", "cHNidP8BAKACAAAAAqsJSaCMWvfEm4IS9Bfi8Vqz9cM9zxU4IagTn4d6W3vkAAAAAAD+////qwlJoIxa98SbghL0F+LxWrP1wz3PFTghqBOfh3pbe+QBAAAAAP7///8CYDvqCwAAAAAZdqkUdopAu9dAy+gdmI5x3ipNXHE5ax2IrI4kAAAAAAAAGXapFG9GILVT+glechue4O/p+gOcykWXiKwAAAAAAAEBItPf9QUAAAAAGXapFNSO0xELlAFMsRS9Mtb00GbcdCVriKwAAQEgAOH1BQAAAAAXqRQ1RebjO4MsRwUPJNPuuTycA5SLx4cBBBYAFIXRNTfy4mVAWjTbr6nj3aAfuCMIACICAurVlmh8qAYEPtw94RbN8p1eklfBls0FXPaYyNAr8k6ZELSmumcAAACAAAAAgAIAAIAAIgIDlPYr6d8ZlSxVh3aK63aYBhrSxKJciU9H2MFitNchPQUQtKa6ZwAAAIABAACAAgAAgAA=")
    psbt.valid("redeemScript with non-witness UTXO does not match the scriptPubKey", "cHNidP8BAJoCAAAAAljoeiG1ba8MI76OcHBFbDNvfLqlyHV5JPVFiHuyq911AAAAAAD/////g40EJ9DsZQpoqka7CwmK6kQiwHGyyng1Kgd5WdB86h0BAAAAAP////8CcKrwCAAAAAAWABTYXCtx0AYLCcmIauuBXlCZHdoSTQDh9QUAAAAAFgAUAK6pouXw+HaliN9VRuh0LR2HAI8AAAAAAAEAuwIAAAABqtc5MQGL0l+ErkALaISL4J23BurCrBgpi6vucatlb4sAAAAASEcwRAIgWPb8fGoz4bMVSNSByCbAFb0wE1qtQs1neQ2rZtKtJDsCIEoc7SYExnNbY5PltBaR3XiwDwxZQvufdRhW+qk4FX26Af7///8CgPD6AgAAAAAXqRQPuUY0IWlrgsgzryQceMF9295JNIfQ8gonAQAAABepFCnKdPigj4GZlCgYXJe12FLkBj9hh2UAAAAiAgLath/0mhTban0CsM0fu3j8SxgxK1tOVNrk26L7/vU210gwRQIhAPYQOLMI3B2oZaNIUnRvAVdyk0IIxtJEVDk82ZvfIhd3AiAFbmdaZ1ptCgK4WxTl4pB02KJam1dgvqKBb2YZEKAG6gEBAwQBAAAAAQRHUiEClYO/Oa4KYJdHrRma3dY0+mEIVZ1sXNObTCGD8auW4H8hAtq2H/SaFNtqfQKwzR+7ePxLGDErW05U2uTbovv+9TbXUq8iBgKVg785rgpgl0etGZrd1jT6YQhVnWxc05tMIYPxq5bgfxDZDGpPAAAAgAAAAIAAAACAIgYC2rYf9JoU22p9ArDNH7t4/EsYMStbTlTa5Nui+/71NtcQ2QxqTwAAAIAAAACAAQAAgAABASAAwusLAAAAABepFLf1+vQOPUClpFmx2zU18rcvqSHohyICAjrdkE89bc9Z3bkGsN7iNSm3/7ntUOXoYVGSaGAiHw5zRzBEAiBl9FulmYtZon/+GnvtAWrx8fkNVLOqj3RQql9WolEDvQIgf3JHA60e25ZoCyhLVtT/y4j3+3Weq74IqjDym4UTg9IBAQMEAQAAAAEEIgAgjCNTFzdDtZXftKB7crqOQuN5fadOh/59nXSX47ICiQMBBUdSIQMIncEMesbbVPkTKa9hczPbOIzq0MIx9yM3nRuZAwsC3CECOt2QTz1tz1nduQaw3uI1Kbf/ue1Q5ehhUZJoYCIfDnNSriIGAjrdkE89bc9Z3bkGsN7iNSm3/7ntUOXoYVGSaGAiHw5zENkMak8AAACAAAAAgAMAAIAiBgMIncEMesbbVPkTKa9hczPbOIzq0MIx9yM3nRuZAwsC3BDZDGpPAAAAgAAAAIACAACAACICA6mkw39ZltOqJdusa1cK8GUDlEkpQkYLNUdT7Z7spYdxENkMak8AAACAAAAAgAQAAIAAIgICf2OZdX0u/1WhNq0CxoSxg4tlVuXxtrNCgqlLa1AFEJYQ2QxqTwAAAIAAAACABQAAgAA=")
    psbt.valid("redeemScript with witness UTXO does not match the scriptPubKey", "cHNidP8BAJoCAAAAAljoeiG1ba8MI76OcHBFbDNvfLqlyHV5JPVFiHuyq911AAAAAAD/////g40EJ9DsZQpoqka7CwmK6kQiwHGyyng1Kgd5WdB86h0BAAAAAP////8CcKrwCAAAAAAWABTYXCtx0AYLCcmIauuBXlCZHdoSTQDh9QUAAAAAFgAUAK6pouXw+HaliN9VRuh0LR2HAI8AAAAAAAEAuwIAAAABqtc5MQGL0l+ErkALaISL4J23BurCrBgpi6vucatlb4sAAAAASEcwRAIgWPb8fGoz4bMVSNSByCbAFb0wE1qtQs1neQ2rZtKtJDsCIEoc7SYExnNbY5PltBaR3XiwDwxZQvufdRhW+qk4FX26Af7///8CgPD6AgAAAAAXqRQPuUY0IWlrgsgzryQceMF9295JNIfQ8gonAQAAABepFCnKdPigj4GZlCgYXJe12FLkBj9hh2UAAAAiAgLath/0mhTban0CsM0fu3j8SxgxK1tOVNrk26L7/vU210gwRQIhAPYQOLMI3B2oZaNIUnRvAVdyk0IIxtJEVDk82ZvfIhd3AiAFbmdaZ1ptCgK4WxTl4pB02KJam1dgvqKBb2YZEKAG6gEBAwQBAAAAAQRHUiEClYO/Oa4KYJdHrRma3dY0+mEIVZ1sXNObTCGD8auW4H8hAtq2H/SaFNtqfQKwzR+7ePxLGDErW05U2uTbovv+9TbXUq4iBgKVg785rgpgl0etGZrd1jT6YQhVnWxc05tMIYPxq5bgfxDZDGpPAAAAgAAAAIAAAACAIgYC2rYf9JoU22p9ArDNH7t4/EsYMStbTlTa5Nui+/71NtcQ2QxqTwAAAIAAAACAAQAAgAABASAAwusLAAAAABepFLf1+vQOPUClpFmx2zU18rcvqSHohyICAjrdkE89bc9Z3bkGsN7iNSm3/7ntUOXoYVGSaGAiHw5zRzBEAiBl9FulmYtZon/+GnvtAWrx8fkNVLOqj3RQql9WolEDvQIgf3JHA60e25ZoCyhLVtT/y4j3+3Weq74IqjDym4UTg9IBAQMEAQAAAAEEIgAgjCNTFzdDtZXftKB7crqOQuN5fadOh/59nXSX47ICiQABBUdSIQMIncEMesbbVPkTKa9hczPbOIzq0MIx9yM3nRuZAwsC3CECOt2QTz1tz1nduQaw3uI1Kbf/ue1Q5ehhUZJoYCIfDnNSriIGAjrdkE89bc9Z3bkGsN7iNSm3/7ntUOXoYVGSaGAiHw5zENkMak8AAACAAAAAgAMAAIAiBgMIncEMesbbVPkTKa9hczPbOIzq0MIx9yM3nRuZAwsC3BDZDGpPAAAAgAAAAIACAACAACICA6mkw39ZltOqJdusa1cK8GUDlEkpQkYLNUdT7Z7spYdxENkMak8AAACAAAAAgAQAAIAAIgICf2OZdX0u/1WhNq0CxoSxg4tlVuXxtrNCgqlLa1AFEJYQ2QxqTwAAAIAAAACABQAAgAA=")
    psbt.valid("witnessScript with witness UTXO does not match the redeemScript", "cHNidP8BAJoCAAAAAljoeiG1ba8MI76OcHBFbDNvfLqlyHV5JPVFiHuyq911AAAAAAD/////g40EJ9DsZQpoqka7CwmK6kQiwHGyyng1Kgd5WdB86h0BAAAAAP////8CcKrwCAAAAAAWABTYXCtx0AYLCcmIauuBXlCZHdoSTQDh9QUAAAAAFgAUAK6pouXw+HaliN9VRuh0LR2HAI8AAAAAAAEAuwIAAAABqtc5MQGL0l+ErkALaISL4J23BurCrBgpi6vucatlb4sAAAAASEcwRAIgWPb8fGoz4bMVSNSByCbAFb0wE1qtQs1neQ2rZtKtJDsCIEoc7SYExnNbY5PltBaR3XiwDwxZQvufdRhW+qk4FX26Af7///8CgPD6AgAAAAAXqRQPuUY0IWlrgsgzryQceMF9295JNIfQ8gonAQAAABepFCnKdPigj4GZlCgYXJe12FLkBj9hh2UAAAAiAgLath/0mhTban0CsM0fu3j8SxgxK1tOVNrk26L7/vU210gwRQIhAPYQOLMI3B2oZaNIUnRvAVdyk0IIxtJEVDk82ZvfIhd3AiAFbmdaZ1ptCgK4WxTl4pB02KJam1dgvqKBb2YZEKAG6gEBAwQBAAAAAQRHUiEClYO/Oa4KYJdHrRma3dY0+mEIVZ1sXNObTCGD8auW4H8hAtq2H/SaFNtqfQKwzR+7ePxLGDErW05U2uTbovv+9TbXUq4iBgKVg785rgpgl0etGZrd1jT6YQhVnWxc05tMIYPxq5bgfxDZDGpPAAAAgAAAAIAAAACAIgYC2rYf9JoU22p9ArDNH7t4/EsYMStbTlTa5Nui+/71NtcQ2QxqTwAAAIAAAACAAQAAgAABASAAwusLAAAAABepFLf1+vQOPUClpFmx2zU18rcvqSHohyICAjrdkE89bc9Z3bkGsN7iNSm3/7ntUOXoYVGSaGAiHw5zRzBEAiBl9FulmYtZon/+GnvtAWrx8fkNVLOqj3RQql9WolEDvQIgf3JHA60e25ZoCyhLVtT/y4j3+3Weq74IqjDym4UTg9IBAQMEAQAAAAEEIgAgjCNTFzdDtZXftKB7crqOQuN5fadOh/59nXSX47ICiQMBBUdSIQMIncEMesbbVPkTKa9hczPbOIzq0MIx9yM3nRuZAwsC3CECOt2QTz1tz1nduQaw3uI1Kbf/ue1Q5ehhUZJoYCIfDnNSrSIGAjrdkE89bc9Z3bkGsN7iNSm3/7ntUOXoYVGSaGAiHw5zENkMak8AAACAAAAAgAMAAIAiBgMIncEMesbbVPkTKa9hczPbOIzq0MIx9yM3nRuZAwsC3BDZDGpPAAAAgAAAAIACAACAACICA6mkw39ZltOqJdusa1cK8GUDlEkpQkYLNUdT7Z7spYdxENkMak8AAACAAAAAgAQAAIAAIgICf2OZdX0u/1WhNq0CxoSxg4tlVuXxtrNCgqlLa1AFEJYQ2QxqTwAAAIAAAACABQAAgAA=")
    psbt.valid("PSBT with one P2TR key only input with internal key and its derivation", "cHNidP8BAFICAAAAASd0Srq/MCf+DWzyOpbu4u+xiO9SMBlUWFiD5ptmJLJCAAAAAAD/////AUjmBSoBAAAAFgAUdo4e60z0IIZgM/gKzv8PlyB0SWkAAAAAAAEBKwDyBSoBAAAAIlEgWiws9bUs8x+DrS6Npj/wMYPs2PYJx1EK6KSOA5EKB1chFv40kGTJjW4qhT+jybEr2LMEoZwZXGDvp+4jkwRtP6IyGQB3Ky2nVgAAgAEAAIAAAACAAQAAAAAAAAABFyD+NJBkyY1uKoU/o8mxK9izBKGcGVxg76fuI5MEbT+iMgAiAgNrdyptt02HU8mKgnlY3mx4qzMSEJ830+AwRIQkLs5z2Bh3Ky2nVAAAgAEAAIAAAACAAAAAAAAAAAAA")
    psbt.valid("PSBT with one P2TR key only input with internal key, its derivation pa", "cHNidP8BAFICAAAAASd0Srq/MCf+DWzyOpbu4u+xiO9SMBlUWFiD5ptmJLJCAAAAAAD/////AUjmBSoBAAAAFgAUdo4e60z0IIZgM/gKzv8PlyB0SWkAAAAAAAEBKwDyBSoBAAAAIlEgWiws9bUs8x+DrS6Npj/wMYPs2PYJx1EK6KSOA5EKB1cBE0C7U+yRe62dkGrxuocYHEi4as5aritTYFpyXKdGJWMUdvxvW67a9PLuD0d/NvWPOXDVuCc7fkl7l68uPxJcl680IRb+NJBkyY1uKoU/o8mxK9izBKGcGVxg76fuI5MEbT+iMhkAdystp1YAAIABAACAAAAAgAEAAAAAAAAAARcg/jSQZMmNbiqFP6PJsSvYswShnBlcYO+n7iOTBG0/ojIAIgIDa3cqbbdNh1PJioJ5WN5seKszEhCfN9PgMESEJC7Oc9gYdystp1QAAIABAACAAAAAgAAAAAAAAAAAAA==")
    psbt.valid("PSBT with one P2TR key only output with internal key and its derivatio", "cHNidP8BAF4CAAAAASd0Srq/MCf+DWzyOpbu4u+xiO9SMBlUWFiD5ptmJLJCAAAAAAD/////AUjmBSoBAAAAIlEgg2mORYxmZOFZXXXaJZfeHiLul9eY5wbEwKS1qYI810MAAAAAAAEBKwDyBSoBAAAAIlEgWiws9bUs8x+DrS6Npj/wMYPs2PYJx1EK6KSOA5EKB1chFv40kGTJjW4qhT+jybEr2LMEoZwZXGDvp+4jkwRtP6IyGQB3Ky2nVgAAgAEAAIAAAACAAQAAAAAAAAABFyD+NJBkyY1uKoU/o8mxK9izBKGcGVxg76fuI5MEbT+iMgABBSARJNp67JLM0GyVRWJkf0N7E4uVchqEvivyJ2u92rPmcSEHESTaeuySzNBslUViZH9DexOLlXIahL4r8idrvdqz5nEZAHcrLadWAACAAQAAgAAAAIAAAAAABQAAAAA=")
    psbt.valid("PSBT with one P2TR script path only input with dummy internal key, scr", "cHNidP8BAF4CAAAAAZvUh2UjC/mnLmYgAflyVW5U8Mb5f+tWvLVgDYF/aZUmAQAAAAD/////AUjmBSoBAAAAIlEgg2mORYxmZOFZXXXaJZfeHiLul9eY5wbEwKS1qYI810MAAAAAAAEBKwDyBSoBAAAAIlEgwiR++/2SrEf29AuNQtFpF1oZ+p+hDkol1/NetN2FtpJiFcFQkpt0waBJVLeLS2A16XpeB4paDyjsltVHv+6azoA6wG99YgWelJehpKJnVp2YdtpgEBr/OONSm5uTnOf5GulwEV8uSQr3zEXE94UR82BXzlxaXFYyWin7RN/CA/NW4fgjICyxOsaCSN6AaqajZZzzwD62gh0JyBFKToaP696GW7bSrMBCFcFQkpt0waBJVLeLS2A16XpeB4paDyjsltVHv+6azoA6wJfG5v6l/3FP9XJEmZkIEOQG6YqhD1v35fZ4S8HQqabOIyBDILC/FvARtT6nvmFZJKp/J+XSmtIOoRVdhIZ2w7rRsqzAYhXBUJKbdMGgSVS3i0tgNel6XgeKWg8o7JbVR7/ums6AOsDNlw4V9T/AyC+VD9Vg/6kZt2FyvgFzaKiZE68HT0ALCRFfLkkK98xFxPeFEfNgV85cWlxWMlop+0TfwgPzVuH4IyD6D3o87zsdDAps59JuF62gsuXJLRnvrUi0GFnLikUcqazAIRYssTrGgkjegGqmo2Wc88A+toIdCcgRSk6Gj+vehlu20jkBzZcOFfU/wMgvlQ/VYP+pGbdhcr4Bc2iomROvB09ACwl3Ky2nVgAAgAEAAIACAACAAAAAAAAAAAAhFkMgsL8W8BG1Pqe+YVkkqn8n5dKa0g6hFV2EhnbDutGyOQERXy5JCvfMRcT3hRHzYFfOXFpcVjJaKftE38ID81bh+HcrLadWAACAAQAAgAEAAIAAAAAAAAAAACEWUJKbdMGgSVS3i0tgNel6XgeKWg8o7JbVR7/ums6AOsAFAHxGHl0hFvoPejzvOx0MCmzn0m4XraCy5cktGe+tSLQYWcuKRRypOQFvfWIFnpSXoaSiZ1admHbaYBAa/zjjUpubk5zn+RrpcHcrLadWAACAAQAAgAMAAIAAAAAAAAAAAAEXIFCSm3TBoElUt4tLYDXpel4HiloPKOyW1Ue/7prOgDrAARgg8DYuL3Wm9CClvePrIh2WrmcgzyX4GJDJWx13WstRXmUAAQUgESTaeuySzNBslUViZH9DexOLlXIahL4r8idrvdqz5nEhBxEk2nrskszQbJVFYmR/Q3sTi5VyGoS+K/Ina73as+ZxGQB3Ky2nVgAAgAEAAIAAAACAAAAAAAUAAAAA")
    psbt.valid("PSBT with one P2TR script path only output with dummy internal key, ta", "cHNidP8BAF4CAAAAASd0Srq/MCf+DWzyOpbu4u+xiO9SMBlUWFiD5ptmJLJCAAAAAAD/////AUjmBSoBAAAAIlEgCoy9yG3hzhwPnK6yLW33ztNoP+Qj4F0eQCqHk0HW9vUAAAAAAAEBKwDyBSoBAAAAIlEgWiws9bUs8x+DrS6Npj/wMYPs2PYJx1EK6KSOA5EKB1chFv40kGTJjW4qhT+jybEr2LMEoZwZXGDvp+4jkwRtP6IyGQB3Ky2nVgAAgAEAAIAAAACAAQAAAAAAAAABFyD+NJBkyY1uKoU/o8mxK9izBKGcGVxg76fuI5MEbT+iMgABBSBQkpt0waBJVLeLS2A16XpeB4paDyjsltVHv+6azoA6wAEGbwLAIiBzblcpAP4SUliaIUPI88efcaBBLSNTr3VelwHHgmlKAqwCwCIgYxxfO1gyuPvev7GXBM7rMjwh9A96JPQ9aO8MwmsSWWmsAcAiIET6pJoDON5IjI3//s37bzKfOAvVZu8gyN9tgT6rHEJzrCEHRPqkmgM43kiMjf/+zftvMp84C9Vm7yDI322BPqscQnM5AfBreYuSoQ7ZqdC7/Trxc6U7FhfaOkFZygCCFs2Fay4Odystp1YAAIABAACAAQAAgAAAAAADAAAAIQdQkpt0waBJVLeLS2A16XpeB4paDyjsltVHv+6azoA6wAUAfEYeXSEHYxxfO1gyuPvev7GXBM7rMjwh9A96JPQ9aO8MwmsSWWk5ARis5AmIl4Xg6nDO67jhyokqenjq7eDy4pbPQ1lhqPTKdystp1YAAIABAACAAgAAgAAAAAADAAAAIQdzblcpAP4SUliaIUPI88efcaBBLSNTr3VelwHHgmlKAjkBKaW0kVCQFi11mv0/4Pk/ozJgVtC0CIy5M8rngmy42Cx3Ky2nVgAAgAEAAIADAACAAAAAAAMAAAAA")
    psbt.valid("PSBT with one P2TR script path only input with dummy internal key, scr", "cHNidP8BAF4CAAAAAZvUh2UjC/mnLmYgAflyVW5U8Mb5f+tWvLVgDYF/aZUmAQAAAAD/////AUjmBSoBAAAAIlEgg2mORYxmZOFZXXXaJZfeHiLul9eY5wbEwKS1qYI810MAAAAAAAEBKwDyBSoBAAAAIlEgwiR++/2SrEf29AuNQtFpF1oZ+p+hDkol1/NetN2FtpJBFCyxOsaCSN6AaqajZZzzwD62gh0JyBFKToaP696GW7bSzZcOFfU/wMgvlQ/VYP+pGbdhcr4Bc2iomROvB09ACwlAv4GNl1fW/+tTi6BX+0wfxOD17xhudlvrVkeR4Cr1/T1eJVHU404z2G8na4LJnHmu0/A5Wgge/NLMLGXdfmk9eUEUQyCwvxbwEbU+p75hWSSqfyfl0prSDqEVXYSGdsO60bIRXy5JCvfMRcT3hRHzYFfOXFpcVjJaKftE38ID81bh+EDh8atvq/omsjbyGDNxncHUKKt2jYD5H5mI2KvvR7+4Y7sfKlKfdowV8AzjTsKDzcB+iPhCi+KPbvZAQ8MpEYEaQRT6D3o87zsdDAps59JuF62gsuXJLRnvrUi0GFnLikUcqW99YgWelJehpKJnVp2YdtpgEBr/OONSm5uTnOf5GulwQOwfA3kgZGHIM0IoVCMyZwirAx8NpKJT7kWq+luMkgNNi2BUkPjNE+APmJmJuX4hX6o28S3uNpPS2szzeBwXV/ZiFcFQkpt0waBJVLeLS2A16XpeB4paDyjsltVHv+6azoA6wG99YgWelJehpKJnVp2YdtpgEBr/OONSm5uTnOf5GulwEV8uSQr3zEXE94UR82BXzlxaXFYyWin7RN/CA/NW4fgjICyxOsaCSN6AaqajZZzzwD62gh0JyBFKToaP696GW7bSrMBCFcFQkpt0waBJVLeLS2A16XpeB4paDyjsltVHv+6azoA6wJfG5v6l/3FP9XJEmZkIEOQG6YqhD1v35fZ4S8HQqabOIyBDILC/FvARtT6nvmFZJKp/J+XSmtIOoRVdhIZ2w7rRsqzAYhXBUJKbdMGgSVS3i0tgNel6XgeKWg8o7JbVR7/ums6AOsDNlw4V9T/AyC+VD9Vg/6kZt2FyvgFzaKiZE68HT0ALCRFfLkkK98xFxPeFEfNgV85cWlxWMlop+0TfwgPzVuH4IyD6D3o87zsdDAps59JuF62gsuXJLRnvrUi0GFnLikUcqazAIRYssTrGgkjegGqmo2Wc88A+toIdCcgRSk6Gj+vehlu20jkBzZcOFfU/wMgvlQ/VYP+pGbdhcr4Bc2iomROvB09ACwl3Ky2nVgAAgAEAAIACAACAAAAAAAAAAAAhFkMgsL8W8BG1Pqe+YVkkqn8n5dKa0g6hFV2EhnbDutGyOQERXy5JCvfMRcT3hRHzYFfOXFpcVjJaKftE38ID81bh+HcrLadWAACAAQAAgAEAAIAAAAAAAAAAACEWUJKbdMGgSVS3i0tgNel6XgeKWg8o7JbVR7/ums6AOsAFAHxGHl0hFvoPejzvOx0MCmzn0m4XraCy5cktGe+tSLQYWcuKRRypOQFvfWIFnpSXoaSiZ1admHbaYBAa/zjjUpubk5zn+RrpcHcrLadWAACAAQAAgAMAAIAAAAAAAAAAAAEXIFCSm3TBoElUt4tLYDXpel4HiloPKOyW1Ue/7prOgDrAARgg8DYuL3Wm9CClvePrIh2WrmcgzyX4GJDJWx13WstRXmUAAQUgESTaeuySzNBslUViZH9DexOLlXIahL4r8idrvdqz5nEhBxEk2nrskszQbJVFYmR/Q3sTi5VyGoS+K/Ina73as+ZxGQB3Ky2nVgAAgAEAAIAAAACAAAAAAAUAAAAA")
    psbt.invalid("Network transaction, not PSBT format", "0200000001268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf6000000006a473044022070b2245123e6bf474d60c5b50c043d4c691a5d2435f09a34a7662a9dc251790a022001329ca9dacf280bdf30740ec0390422422c81cb45839457aeb76fc12edd95b3012102657d118d3357b8e0f4c2cd46db7b39f6d9c38d9a70abcb9b2de5dc8dbfe4ce31feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e1300")
    psbt.invalid("PSBT missing outputs", "70736274ff0100750200000001268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf60000000000feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e1300000100fda5010100000000010289a3c71eab4d20e0371bbba4cc698fa295c9463afa2e397f8533ccb62f9567e50100000017160014be18d152a9b012039daf3da7de4f53349eecb985ffffffff86f8aa43a71dff1448893a530a7237ef6b4608bbb2dd2d0171e63aec6a4890b40100000017160014fe3e9ef1a745e974d902c4355943abcb34bd5353ffffffff0200c2eb0b000000001976a91485cff1097fd9e008bb34af709c62197b38978a4888ac72fef84e2c00000017a914339725ba21efd62ac753a9bcd067d6c7a6a39d05870247304402202712be22e0270f394f568311dc7ca9a68970b8025fdd3b240229f07f8a5f3a240220018b38d7dcd314e734c9276bd6fb40f673325bc4baa144c800d2f2f02db2765c012103d2e15674941bad4a996372cb87e1856d3652606d98562fe39c5e9e7e413f210502483045022100d12b852d85dcd961d2f5f4ab660654df6eedcc794c0c33ce5cc309ffb5fce58d022067338a8e0e1725c197fb1a88af59f51e44e4255b20167c8684031c05d1f2592a01210223b72beef0965d10be0778efecd61fcac6f79a4ea169393380734464f84f2ab30000000000")
    psbt.invalid("PSBT where one input has a filled scriptSig in the unsigned tx", "70736274ff0100fd0a010200000002ab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be4000000006a47304402204759661797c01b036b25928948686218347d89864b719e1f7fcf57d1e511658702205309eabf56aa4d8891ffd111fdf1336f3a29da866d7f8486d75546ceedaf93190121035cdc61fc7ba971c0b501a646a2a83b102cb43881217ca682dc86e2d73fa88292feffffffab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be40100000000feffffff02603bea0b000000001976a914768a40bbd740cbe81d988e71de2a4d5c71396b1d88ac8e240000000000001976a9146f4620b553fa095e721b9ee0efe9fa039cca459788ac00000000000001012000e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787010416001485d13537f2e265405a34dbafa9e3dda01fb82308000000")
    psbt.invalid("PSBT where inputs and outputs are provided but without an unsigned tx", "70736274ff000100fda5010100000000010289a3c71eab4d20e0371bbba4cc698fa295c9463afa2e397f8533ccb62f9567e50100000017160014be18d152a9b012039daf3da7de4f53349eecb985ffffffff86f8aa43a71dff1448893a530a7237ef6b4608bbb2dd2d0171e63aec6a4890b40100000017160014fe3e9ef1a745e974d902c4355943abcb34bd5353ffffffff0200c2eb0b000000001976a91485cff1097fd9e008bb34af709c62197b38978a4888ac72fef84e2c00000017a914339725ba21efd62ac753a9bcd067d6c7a6a39d05870247304402202712be22e0270f394f568311dc7ca9a68970b8025fdd3b240229f07f8a5f3a240220018b38d7dcd314e734c9276bd6fb40f673325bc4baa144c800d2f2f02db2765c012103d2e15674941bad4a996372cb87e1856d3652606d98562fe39c5e9e7e413f210502483045022100d12b852d85dcd961d2f5f4ab660654df6eedcc794c0c33ce5cc309ffb5fce58d022067338a8e0e1725c197fb1a88af59f51e44e4255b20167c8684031c05d1f2592a01210223b72beef0965d10be0778efecd61fcac6f79a4ea169393380734464f84f2ab30000000000")
    psbt.invalid("PSBT with duplicate keys in an input", "70736274ff0100750200000001268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf60000000000feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e1300000100fda5010100000000010289a3c71eab4d20e0371bbba4cc698fa295c9463afa2e397f8533ccb62f9567e50100000017160014be18d152a9b012039daf3da7de4f53349eecb985ffffffff86f8aa43a71dff1448893a530a7237ef6b4608bbb2dd2d0171e63aec6a4890b40100000017160014fe3e9ef1a745e974d902c4355943abcb34bd5353ffffffff0200c2eb0b000000001976a91485cff1097fd9e008bb34af709c62197b38978a4888ac72fef84e2c00000017a914339725ba21efd62ac753a9bcd067d6c7a6a39d05870247304402202712be22e0270f394f568311dc7ca9a68970b8025fdd3b240229f07f8a5f3a240220018b38d7dcd314e734c9276bd6fb40f673325bc4baa144c800d2f2f02db2765c012103d2e15674941bad4a996372cb87e1856d3652606d98562fe39c5e9e7e413f210502483045022100d12b852d85dcd961d2f5f4ab660654df6eedcc794c0c33ce5cc309ffb5fce58d022067338a8e0e1725c197fb1a88af59f51e44e4255b20167c8684031c05d1f2592a01210223b72beef0965d10be0778efecd61fcac6f79a4ea169393380734464f84f2ab30000000001003f0200000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000ffffffff010000000000000000036a010000000000000000")
    psbt.invalid("PSBT with invalid global transaction typed key", "70736274ff020001550200000001279a2323a5dfb51fc45f220fa58b0fc13e1e3342792a85d7e36cd6333b5cbc390000000000ffffffff01a05aea0b000000001976a914ffe9c0061097cc3b636f2cb0460fa4fc427d2b4588ac0000000000010120955eea0b0000000017a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87220203b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4646304302200424b58effaaa694e1559ea5c93bbfd4a89064224055cdf070b6771469442d07021f5c8eb0fea6516d60b8acb33ad64ede60e8785bfb3aa94b99bdf86151db9a9a010104220020771fd18ad459666dd49f3d564e3dbc42f4c84774e360ada16816a8ed488d5681010547522103b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd462103de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd52ae220603b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4610b4a6ba67000000800000008004000080220603de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd10b4a6ba670000008000000080050000800000")
    psbt.invalid("PSBT with invalid input witness utxo typed key", "70736274ff0100550200000001279a2323a5dfb51fc45f220fa58b0fc13e1e3342792a85d7e36cd6333b5cbc390000000000ffffffff01a05aea0b000000001976a914ffe9c0061097cc3b636f2cb0460fa4fc427d2b4588ac000000000002010020955eea0b0000000017a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87220203b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4646304302200424b58effaaa694e1559ea5c93bbfd4a89064224055cdf070b6771469442d07021f5c8eb0fea6516d60b8acb33ad64ede60e8785bfb3aa94b99bdf86151db9a9a010104220020771fd18ad459666dd49f3d564e3dbc42f4c84774e360ada16816a8ed488d5681010547522103b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd462103de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd52ae220603b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4610b4a6ba67000000800000008004000080220603de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd10b4a6ba670000008000000080050000800000")
    psbt.invalid("PSBT with invalid pubkey length for input partial signature typed key", "70736274ff0100550200000001279a2323a5dfb51fc45f220fa58b0fc13e1e3342792a85d7e36cd6333b5cbc390000000000ffffffff01a05aea0b000000001976a914ffe9c0061097cc3b636f2cb0460fa4fc427d2b4588ac0000000000010120955eea0b0000000017a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87210203b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd46304302200424b58effaaa694e1559ea5c93bbfd4a89064224055cdf070b6771469442d07021f5c8eb0fea6516d60b8acb33ad64ede60e8785bfb3aa94b99bdf86151db9a9a010104220020771fd18ad459666dd49f3d564e3dbc42f4c84774e360ada16816a8ed488d5681010547522103b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd462103de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd52ae220603b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4610b4a6ba67000000800000008004000080220603de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd10b4a6ba670000008000000080050000800000")
    psbt.invalid("PSBT with invalid redeemscript typed key", "70736274ff0100550200000001279a2323a5dfb51fc45f220fa58b0fc13e1e3342792a85d7e36cd6333b5cbc390000000000ffffffff01a05aea0b000000001976a914ffe9c0061097cc3b636f2cb0460fa4fc427d2b4588ac0000000000010120955eea0b0000000017a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87220203b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4646304302200424b58effaaa694e1559ea5c93bbfd4a89064224055cdf070b6771469442d07021f5c8eb0fea6516d60b8acb33ad64ede60e8785bfb3aa94b99bdf86151db9a9a01020400220020771fd18ad459666dd49f3d564e3dbc42f4c84774e360ada16816a8ed488d5681010547522103b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd462103de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd52ae220603b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4610b4a6ba67000000800000008004000080220603de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd10b4a6ba670000008000000080050000800000")
    psbt.invalid("PSBT with invalid witnessscript typed key", "70736274ff0100550200000001279a2323a5dfb51fc45f220fa58b0fc13e1e3342792a85d7e36cd6333b5cbc390000000000ffffffff01a05aea0b000000001976a914ffe9c0061097cc3b636f2cb0460fa4fc427d2b4588ac0000000000010120955eea0b0000000017a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87220203b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4646304302200424b58effaaa694e1559ea5c93bbfd4a89064224055cdf070b6771469442d07021f5c8eb0fea6516d60b8acb33ad64ede60e8785bfb3aa94b99bdf86151db9a9a010104220020771fd18ad459666dd49f3d564e3dbc42f4c84774e360ada16816a8ed488d568102050047522103b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd462103de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd52ae220603b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4610b4a6ba67000000800000008004000080220603de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd10b4a6ba670000008000000080050000800000")
    psbt.invalid("PSBT with invalid pubkey in input BIP 32 derivation paths typed key", "70736274ff0100550200000001279a2323a5dfb51fc45f220fa58b0fc13e1e3342792a85d7e36cd6333b5cbc390000000000ffffffff01a05aea0b000000001976a914ffe9c0061097cc3b636f2cb0460fa4fc427d2b4588ac0000000000010120955eea0b0000000017a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87220203b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4646304302200424b58effaaa694e1559ea5c93bbfd4a89064224055cdf070b6771469442d07021f5c8eb0fea6516d60b8acb33ad64ede60e8785bfb3aa94b99bdf86151db9a9a010104220020771fd18ad459666dd49f3d564e3dbc42f4c84774e360ada16816a8ed488d5681010547522103b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd462103de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd52ae210603b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd10b4a6ba67000000800000008004000080220603de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd10b4a6ba670000008000000080050000800000")
    psbt.invalid("PSBT with invalid non-witness utxo typed key", "70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f0000000000020000bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f6187650000000107da00473044022074018ad4180097b873323c0015720b3684cc8123891048e7dbcd9b55ad679c99022073d369b740e3eb53dcefa33823c8070514ca55a7dd9544f157c167913261118c01483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae0001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8870107232200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b20289030108da0400473044022062eb7a556107a7c73f45ac4ab5a1dddf6f7075fb1275969a7f383efff784bcb202200c05dbb7470dbf2f08557dd356c7325c1ed30913e996cd3840945db12228da5f01473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d20147522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae00220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000")
    psbt.invalid("PSBT with invalid final scriptsig typed key", "70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f618765000000020700da00473044022074018ad4180097b873323c0015720b3684cc8123891048e7dbcd9b55ad679c99022073d369b740e3eb53dcefa33823c8070514ca55a7dd9544f157c167913261118c01483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae0001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8870107232200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b20289030108da0400473044022062eb7a556107a7c73f45ac4ab5a1dddf6f7075fb1275969a7f383efff784bcb202200c05dbb7470dbf2f08557dd356c7325c1ed30913e996cd3840945db12228da5f01473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d20147522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae00220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000")
    psbt.invalid("PSBT with invalid final script witness typed key", "70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f6187650000000107da00473044022074018ad4180097b873323c0015720b3684cc8123891048e7dbcd9b55ad679c99022073d369b740e3eb53dcefa33823c8070514ca55a7dd9544f157c167913261118c01483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae0001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8870107232200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b2028903020800da0400473044022062eb7a556107a7c73f45ac4ab5a1dddf6f7075fb1275969a7f383efff784bcb202200c05dbb7470dbf2f08557dd356c7325c1ed30913e996cd3840945db12228da5f01473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d20147522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae00220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000")
    psbt.invalid("PSBT with invalid pubkey in output BIP 32 derivation paths typed key", "70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f6187650000000107da00473044022074018ad4180097b873323c0015720b3684cc8123891048e7dbcd9b55ad679c99022073d369b740e3eb53dcefa33823c8070514ca55a7dd9544f157c167913261118c01483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae0001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8870107232200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b20289030108da0400473044022062eb7a556107a7c73f45ac4ab5a1dddf6f7075fb1275969a7f383efff784bcb202200c05dbb7470dbf2f08557dd356c7325c1ed30913e996cd3840945db12228da5f01473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d20147522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae00210203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca58710d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000")
    psbt.invalid("PSBT with invalid input sighash type typed key", "70736274ff0100730200000001301ae986e516a1ec8ac5b4bc6573d32f83b465e23ad76167d68b38e730b4dbdb0000000000ffffffff02747b01000000000017a91403aa17ae882b5d0d54b25d63104e4ffece7b9ea2876043993b0000000017a914b921b1ba6f722e4bfa83b6557a3139986a42ec8387000000000001011f00ca9a3b00000000160014d2d94b64ae08587eefc8eeb187c601e939f9037c0203000100000000010016001462e9e982fff34dd8239610316b090cd2a3b747cb000100220020876bad832f1d168015ed41232a9ea65a1815d9ef13c0ef8759f64b5b2b278a65010125512103b7ce23a01c5b4bf00a642537cdfabb315b668332867478ef51309d2bd57f8a8751ae00")
    psbt.invalid("PSBT with invalid output redeemScript typed key", "70736274ff0100730200000001301ae986e516a1ec8ac5b4bc6573d32f83b465e23ad76167d68b38e730b4dbdb0000000000ffffffff02747b01000000000017a91403aa17ae882b5d0d54b25d63104e4ffece7b9ea2876043993b0000000017a914b921b1ba6f722e4bfa83b6557a3139986a42ec8387000000000001011f00ca9a3b00000000160014d2d94b64ae08587eefc8eeb187c601e939f9037c0002000016001462e9e982fff34dd8239610316b090cd2a3b747cb000100220020876bad832f1d168015ed41232a9ea65a1815d9ef13c0ef8759f64b5b2b278a65010125512103b7ce23a01c5b4bf00a642537cdfabb315b668332867478ef51309d2bd57f8a8751ae00")
    psbt.invalid("PSBT with invalid output witnessScript typed key", "70736274ff0100730200000001301ae986e516a1ec8ac5b4bc6573d32f83b465e23ad76167d68b38e730b4dbdb0000000000ffffffff02747b01000000000017a91403aa17ae882b5d0d54b25d63104e4ffece7b9ea2876043993b0000000017a914b921b1ba6f722e4bfa83b6557a3139986a42ec8387000000000001011f00ca9a3b00000000160014d2d94b64ae08587eefc8eeb187c601e939f9037c00010016001462e9e982fff34dd8239610316b090cd2a3b747cb000100220020876bad832f1d168015ed41232a9ea65a1815d9ef13c0ef8759f64b5b2b278a6502010025512103b7ce23a01c5b4bf00a642537cdfabb315b668332867478ef51309d2bd57f8a8751ae00")
    psbt.invalid("PSBT with unsigned tx serialized with witness serialization format", "70736274ff01007802000000000101268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf60000000000feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc78700b32e1300000100fda5010100000000010289a3c71eab4d20e0371bbba4cc698fa295c9463afa2e397f8533ccb62f9567e50100000017160014be18d152a9b012039daf3da7de4f53349eecb985ffffffff86f8aa43a71dff1448893a530a7237ef6b4608bbb2dd2d0171e63aec6a4890b40100000017160014fe3e9ef1a745e974d902c4355943abcb34bd5353ffffffff0200c2eb0b000000001976a91485cff1097fd9e008bb34af709c62197b38978a4888ac72fef84e2c00000017a914339725ba21efd62ac753a9bcd067d6c7a6a39d05870247304402202712be22e0270f394f568311dc7ca9a68970b8025fdd3b240229f07f8a5f3a240220018b38d7dcd314e734c9276bd6fb40f673325bc4baa144c800d2f2f02db2765c012103d2e15674941bad4a996372cb87e1856d3652606d98562fe39c5e9e7e413f210502483045022100d12b852d85dcd961d2f5f4ab660654df6eedcc794c0c33ce5cc309ffb5fce58d022067338a8e0e1725c197fb1a88af59f51e44e4255b20167c8684031c05d1f2592a01210223b72beef0965d10be0778efecd61fcac6f79a4ea169393380734464f84f2ab300000000000000")
    psbt.invalid("PSBT with an invalid value data due to its size being not the stated s", "70736274ff0100337401ff0700010000000100ff01000a73317428ff0000000001ff010301000001000000000000000076010000004100090000000000")
    psbt.invalid("PSBT With PSBT_IN_TAP_INTERNAL_KEY key that is too long (incorrectly s", "70736274ff010071020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff02787c01000000000016001483a7e34bd99ff03a4962ef8a1a101bb295461ece606b042a010000001600147ac369df1b20e033d6116623957b0ac49f3c52e8000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a075701172102fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232000000")
    psbt.invalid("PSBT With PSBT_IN_TAP_KEY_SIG signature that is too short", "70736274ff010071020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff02787c01000000000016001483a7e34bd99ff03a4962ef8a1a101bb295461ece606b042a010000001600147ac369df1b20e033d6116623957b0ac49f3c52e8000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a075701133f173bb3d36c074afb716fec6307a069a2e450b995f3c82785945ab8df0e24260dcd703b0cbf34de399184a9481ac2b3586db6601f026a77f7e4938481bc3475000000")
    psbt.invalid("PSBT With PSBT_IN_TAP_KEY_SIG signature that is too long", "70736274ff010071020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff02787c01000000000016001483a7e34bd99ff03a4962ef8a1a101bb295461ece606b042a010000001600147ac369df1b20e033d6116623957b0ac49f3c52e8000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757011342173bb3d36c074afb716fec6307a069a2e450b995f3c82785945ab8df0e24260dcd703b0cbf34de399184a9481ac2b3586db6601f026a77f7e4938481bc34751701aa000000")
    psbt.invalid("PSBT With PSBT_IN_TAP_BIP32_DERIVATION key that is too long (incorrect", "70736274ff010071020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff02787c01000000000016001483a7e34bd99ff03a4962ef8a1a101bb295461ece606b042a010000001600147ac369df1b20e033d6116623957b0ac49f3c52e8000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757221602fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2321900772b2da75600008001000080000000800100000000000000000000")
    psbt.invalid("PSBT With PSBT_OUT_TAP_INTERNAL_KEY key that is too long (incorrectly ", "70736274ff01007d020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff02887b0100000000001600142382871c7e8421a00093f754d91281e675874b9f606b042a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757000001052102fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa23200")
    psbt.invalid("PSBT With PSBT_OUT_TAP_BIP32_DERIVATION key that is too long (incorrec", "70736274ff01007d020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff02887b0100000000001600142382871c7e8421a00093f754d91281e675874b9f606b042a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a07570000220702fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2321900772b2da7560000800100008000000080010000000000000000")
    psbt.invalid("PSBT With PSBT_IN_TAP_SCRIPT_SIG key that is too long (incorrectly ser", "70736274ff01005e02000000019bd48765230bf9a72e662001f972556e54f0c6f97feb56bcb5600d817f6995260100000000ffffffff0148e6052a01000000225120030da4fce4f7db28c2cb2951631e003713856597fe963882cb500e68112cca63000000000001012b00f2052a01000000225120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b6924214022cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b094089756aa3739ccc689ec0fcf3a360be32cc0b59b16e93a1e8bb4605726b2ca7a3ff706c4176649632b2cc68e1f912b8a578e3719ce7710885c7a966f49bcd43cb0000")
    psbt.invalid("PSBT With PSBT_IN_TAP_SCRIPT_SIG signature that is too long", "70736274ff01005e02000000019bd48765230bf9a72e662001f972556e54f0c6f97feb56bcb5600d817f6995260100000000ffffffff0148e6052a01000000225120030da4fce4f7db28c2cb2951631e003713856597fe963882cb500e68112cca63000000000001012b00f2052a01000000225120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b69241142cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b094289756aa3739ccc689ec0fcf3a360be32cc0b59b16e93a1e8bb4605726b2ca7a3ff706c4176649632b2cc68e1f912b8a578e3719ce7710885c7a966f49bcd43cb01010000")
    psbt.invalid("PSBT With PSBT_IN_TAP_SCRIPT_SIG signature that is too short", "70736274ff01005e02000000019bd48765230bf9a72e662001f972556e54f0c6f97feb56bcb5600d817f6995260100000000ffffffff0148e6052a01000000225120030da4fce4f7db28c2cb2951631e003713856597fe963882cb500e68112cca63000000000001012b00f2052a01000000225120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b69241142cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b093f89756aa3739ccc689ec0fcf3a360be32cc0b59b16e93a1e8bb4605726b2ca7a3ff706c4176649632b2cc68e1f912b8a578e3719ce7710885c7a966f49bcd430000")
    psbt.invalid("PSBT With PSBT_IN_TAP_LEAF_SCRIPT Control block that is too long", "70736274ff01005e02000000019bd48765230bf9a72e662001f972556e54f0c6f97feb56bcb5600d817f6995260100000000ffffffff0148e6052a01000000225120030da4fce4f7db28c2cb2951631e003713856597fe963882cb500e68112cca63000000000001012b00f2052a01000000225120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b6926315c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac06f7d62059e9497a1a4a267569d9876da60101aff38e3529b9b939ce7f91ae970115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f80023202cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2acc00000")
    psbt.invalid("PSBT With PSBT_IN_TAP_LEAF_SCRIPT Control block that is too short", "70736274ff01005e02000000019bd48765230bf9a72e662001f972556e54f0c6f97feb56bcb5600d817f6995260100000000ffffffff0148e6052a01000000225120030da4fce4f7db28c2cb2951631e003713856597fe963882cb500e68112cca63000000000001012b00f2052a01000000225120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b6926115c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac06f7d62059e9497a1a4a267569d9876da60101aff38e3529b9b939ce7f91ae970115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e123202cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2acc00000")
    psbt.fields("PSBT with one P2PKH input. Outputs are empty", "70736274ff0100750200000001268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf60000000000feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e1300000100fda5010100000000010289a3c71eab4d20e0371bbba4cc698fa295c9463afa2e397f8533ccb62f9567e50100000017160014be18d152a9b012039daf3da7de4f53349eecb985ffffffff86f8aa43a71dff1448893a530a7237ef6b4608bbb2dd2d0171e63aec6a4890b40100000017160014fe3e9ef1a745e974d902c4355943abcb34bd5353ffffffff0200c2eb0b000000001976a91485cff1097fd9e008bb34af709c62197b38978a4888ac72fef84e2c00000017a914339725ba21efd62ac753a9bcd067d6c7a6a39d05870247304402202712be22e0270f394f568311dc7ca9a68970b8025fdd3b240229f07f8a5f3a240220018b38d7dcd314e734c9276bd6fb40f673325bc4baa144c800d2f2f02db2765c012103d2e15674941bad4a996372cb87e1856d3652606d98562fe39c5e9e7e413f210502483045022100d12b852d85dcd961d2f5f4ab660654df6eedcc794c0c33ce5cc309ffb5fce58d022067338a8e0e1725c197fb1a88af59f51e44e4255b20167c8684031c05d1f2592a01210223b72beef0965d10be0778efecd61fcac6f79a4ea169393380734464f84f2ab300000000000000", "wu=-,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-|od=0,od1=-,oik=-,otd=0,otd1=-;od=0,od1=-,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2PKH input and one P2SH-P2WPKH input. First i", "70736274ff0100a00200000002ab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be40000000000feffffffab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be40100000000feffffff02603bea0b000000001976a914768a40bbd740cbe81d988e71de2a4d5c71396b1d88ac8e240000000000001976a9146f4620b553fa095e721b9ee0efe9fa039cca459788ac000000000001076a47304402204759661797c01b036b25928948686218347d89864b719e1f7fcf57d1e511658702205309eabf56aa4d8891ffd111fdf1336f3a29da866d7f8486d75546ceedaf93190121035cdc61fc7ba971c0b501a646a2a83b102cb43881217ca682dc86e2d73fa882920001012000e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787010416001485d13537f2e265405a34dbafa9e3dda01fb82308000000", "wu=-,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-;wu=0:100000000:a9143545e6e33b832c47050f24d3eeb93c9c03948bc787,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-|od=0,od1=-,oik=-,otd=0,otd1=-;od=0,od1=-,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2PKH input which has a non-final scriptSig an", "70736274ff0100750200000001268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf60000000000feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e1300000100fda5010100000000010289a3c71eab4d20e0371bbba4cc698fa295c9463afa2e397f8533ccb62f9567e50100000017160014be18d152a9b012039daf3da7de4f53349eecb985ffffffff86f8aa43a71dff1448893a530a7237ef6b4608bbb2dd2d0171e63aec6a4890b40100000017160014fe3e9ef1a745e974d902c4355943abcb34bd5353ffffffff0200c2eb0b000000001976a91485cff1097fd9e008bb34af709c62197b38978a4888ac72fef84e2c00000017a914339725ba21efd62ac753a9bcd067d6c7a6a39d05870247304402202712be22e0270f394f568311dc7ca9a68970b8025fdd3b240229f07f8a5f3a240220018b38d7dcd314e734c9276bd6fb40f673325bc4baa144c800d2f2f02db2765c012103d2e15674941bad4a996372cb87e1856d3652606d98562fe39c5e9e7e413f210502483045022100d12b852d85dcd961d2f5f4ab660654df6eedcc794c0c33ce5cc309ffb5fce58d022067338a8e0e1725c197fb1a88af59f51e44e4255b20167c8684031c05d1f2592a01210223b72beef0965d10be0778efecd61fcac6f79a4ea169393380734464f84f2ab30000000001030401000000000000", "wu=-,ps=0,sh=1,d=0,d1=-,ik=-,ks=-,td=0,td1=-|od=0,od1=-,oik=-,otd=0,otd1=-;od=0,od1=-,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2PKH input and one P2SH-P2WPKH input both wit", "70736274ff0100a00200000002ab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be40000000000feffffffab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be40100000000feffffff02603bea0b000000001976a914768a40bbd740cbe81d988e71de2a4d5c71396b1d88ac8e240000000000001976a9146f4620b553fa095e721b9ee0efe9fa039cca459788ac00000000000100df0200000001268171371edff285e937adeea4b37b78000c0566cbb3ad64641713ca42171bf6000000006a473044022070b2245123e6bf474d60c5b50c043d4c691a5d2435f09a34a7662a9dc251790a022001329ca9dacf280bdf30740ec0390422422c81cb45839457aeb76fc12edd95b3012102657d118d3357b8e0f4c2cd46db7b39f6d9c38d9a70abcb9b2de5dc8dbfe4ce31feffffff02d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e13000001012000e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787010416001485d13537f2e265405a34dbafa9e3dda01fb8230800220202ead596687ca806043edc3de116cdf29d5e9257c196cd055cf698c8d02bf24e9910b4a6ba670000008000000080020000800022020394f62be9df19952c5587768aeb7698061ad2c4a25c894f47d8c162b4d7213d0510b4a6ba6700000080010000800200008000", "wu=-,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-;wu=0:100000000:a9143545e6e33b832c47050f24d3eeb93c9c03948bc787,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-|od=1,od1=b4a6ba67@2147483648/2147483648/2147483650,oik=-,otd=0,otd1=-;od=1,od1=b4a6ba67@2147483648/2147483649/2147483650,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2SH-P2WSH input of a 2-of-2 multisig, redeemS", "70736274ff0100550200000001279a2323a5dfb51fc45f220fa58b0fc13e1e3342792a85d7e36cd6333b5cbc390000000000ffffffff01a05aea0b000000001976a914ffe9c0061097cc3b636f2cb0460fa4fc427d2b4588ac0000000000010120955eea0b0000000017a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87220203b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4646304302200424b58effaaa694e1559ea5c93bbfd4a89064224055cdf070b6771469442d07021f5c8eb0fea6516d60b8acb33ad64ede60e8785bfb3aa94b99bdf86151db9a9a010104220020771fd18ad459666dd49f3d564e3dbc42f4c84774e360ada16816a8ed488d5681010547522103b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd462103de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd52ae220603b1341ccba7683b6af4f1238cd6e97e7167d569fac47f1e48d47541844355bd4610b4a6ba67000000800000008004000080220603de55d1e1dac805e3f8a58c1fbf9b94c02f3dbaafe127fefca4995f26f82083bd10b4a6ba670000008000000080050000800000", "wu=0:199909013:a9146345200f68d189e1adc0df1c4d16ea8f14c0dbeb87,ps=1,sh=-,d=2,d1=b4a6ba67@2147483648/2147483648/2147483652,ik=-,ks=-,td=0,td1=-|od=0,od1=-,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2WSH input of a 2-of-2 multisig. witnessScrip", "70736274ff01005202000000019dfc6628c26c5899fe1bd3dc338665bfd55d7ada10f6220973df2d386dec12760100000000ffffffff01f03dcd1d000000001600147b3a00bfdc14d27795c2b74901d09da6ef133579000000004f01043587cf02da3fd0088000000097048b1ad0445b1ec8275517727c87b4e4ebc18a203ffa0f94c01566bd38e9000351b743887ee1d40dc32a6043724f2d6459b3b5a4d73daec8fbae0472f3bc43e20cd90c6a4fae000080000000804f01043587cf02da3fd00880000001b90452427139cd78c2cff2444be353cd58605e3e513285e528b407fae3f6173503d30a5e97c8adbc557dac2ad9a7e39c1722ebac69e668b6f2667cc1d671c83cab0cd90c6a4fae000080010000800001012b0065cd1d000000002200202c5486126c4978079a814e13715d65f36459e4d6ccaded266d0508645bafa6320105475221029da12cdb5b235692b91536afefe5c91c3ab9473d8e43b533836ab456299c88712103372b34234ed7cf9c1fea5d05d441557927be9542b162eb02e1ab2ce80224c00b52ae2206029da12cdb5b235692b91536afefe5c91c3ab9473d8e43b533836ab456299c887110d90c6a4fae0000800000008000000000220603372b34234ed7cf9c1fea5d05d441557927be9542b162eb02e1ab2ce80224c00b10d90c6a4fae0000800100008000000000002202039eff1f547a1d5f92dfa2ba7af6ac971a4bd03ba4a734b03156a256b8ad3a1ef910ede45cc500000080000000800100008000", "wu=0:500000000:00202c5486126c4978079a814e13715d65f36459e4d6ccaded266d0508645bafa632,ps=0,sh=-,d=2,d1=d90c6a4f@2147483822/2147483648/0,ik=-,ks=-,td=0,td1=-|od=1,od1=ede45cc5@2147483648/2147483648/2147483649,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with unknown types in the inputs.", "70736274ff01003f0200000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000ffffffff010000000000000000036a010000000000000af00102030405060708090f0102030405060708090a0b0c0d0e0f0000", "wu=-,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-|od=0,od1=-,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with `PSBT_GLOBAL_XPUB`.", "70736274ff01009d0100000002710ea76ab45c5cb6438e607e59cc037626981805ae9e0dfd9089012abb0be5350100000000ffffffff190994d6a8b3c8c82ccbcfb2fba4106aa06639b872a8d447465c0d42588d6d670000000000ffffffff0200e1f505000000001976a914b6bc2c0ee5655a843d79afedd0ccc3f7dd64340988ac605af405000000001600141188ef8e4ce0449eaac8fb141cbf5a1176e6a088000000004f010488b21e039e530cac800000003dbc8a5c9769f031b17e77fea1518603221a18fd18f2b9a54c6c8c1ac75cbc3502f230584b155d1c7f1cd45120a653c48d650b431b67c5b2c13f27d7142037c1691027569c503100008000000080000000800001011f00e1f5050000000016001433b982f91b28f160c920b4ab95e58ce50dda3a4a220203309680f33c7de38ea6a47cd4ecd66f1f5a49747c6ffb8808ed09039243e3ad5c47304402202d704ced830c56a909344bd742b6852dccd103e963bae92d38e75254d2bb424502202d86c437195df46c0ceda084f2a291c3da2d64070f76bf9b90b195e7ef28f77201220603309680f33c7de38ea6a47cd4ecd66f1f5a49747c6ffb8808ed09039243e3ad5c1827569c5031000080000000800000008000000000010000000001011f00e1f50500000000160014388fb944307eb77ef45197d0b0b245e079f011de220202c777161f73d0b7c72b9ee7bde650293d13f095bc7656ad1f525da5fd2e10b11047304402204cb1fb5f869c942e0e26100576125439179ae88dca8a9dc3ba08f7953988faa60220521f49ca791c27d70e273c9b14616985909361e25be274ea200d7e08827e514d01220602c777161f73d0b7c72b9ee7bde650293d13f095bc7656ad1f525da5fd2e10b1101827569c5031000080000000800000008000000000000000000000220202d20ca502ee289686d21815bd43a80637b0698e1fbcdbe4caed445f6c1a0a90ef1827569c50310000800000008000000080000000000400000000", "wu=0:100000000:001433b982f91b28f160c920b4ab95e58ce50dda3a4a,ps=1,sh=-,d=1,d1=27569c50@2147483697/2147483648/2147483648/0/1,ik=-,ks=-,td=0,td1=-;wu=0:100000000:0014388fb944307eb77ef45197d0b0b245e079f011de,ps=1,sh=-,d=1,d1=27569c50@2147483697/2147483648/2147483648/0/0,ik=-,ks=-,td=0,td1=-|od=0,od1=-,oik=-,otd=0,otd1=-;od=1,od1=27569c50@2147483697/2147483648/2147483648/0/4,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with global unsigned tx that has 0 inputs and 0 outputs", "70736274ff01000a0000000000000000000000", "|")
    psbt.fields("PSBT with 0 inputs", "70736274ff01004c020000000002d3dff505000000001976a914d0c59903c5bac2868760e90fd521a4665aa7652088ac00e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787b32e1300000000", "|od=0,od1=-,oik=-,otd=0,otd1=-;od=0,od1=-,oik=-,otd=0,otd1=-")
    psbt.fields("A Witness UTXO is provided for a non-witness input", "70736274ff0100a00200000002ab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be40000000000feffffffab0949a08c5af7c49b8212f417e2f15ab3f5c33dcf153821a8139f877a5b7be40100000000feffffff02603bea0b000000001976a914768a40bbd740cbe81d988e71de2a4d5c71396b1d88ac8e240000000000001976a9146f4620b553fa095e721b9ee0efe9fa039cca459788ac0000000000010122d3dff505000000001976a914d48ed3110b94014cb114bd32d6f4d066dc74256b88ac0001012000e1f5050000000017a9143545e6e33b832c47050f24d3eeb93c9c03948bc787010416001485d13537f2e265405a34dbafa9e3dda01fb8230800220202ead596687ca806043edc3de116cdf29d5e9257c196cd055cf698c8d02bf24e9910b4a6ba670000008000000080020000800022020394f62be9df19952c5587768aeb7698061ad2c4a25c894f47d8c162b4d7213d0510b4a6ba6700000080010000800200008000", "wu=0:99999699:76a914d48ed3110b94014cb114bd32d6f4d066dc74256b88ac,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-;wu=0:100000000:a9143545e6e33b832c47050f24d3eeb93c9c03948bc787,ps=0,sh=-,d=0,d1=-,ik=-,ks=-,td=0,td1=-|od=1,od1=b4a6ba67@2147483648/2147483648/2147483650,oik=-,otd=0,otd1=-;od=1,od1=b4a6ba67@2147483648/2147483649/2147483650,oik=-,otd=0,otd1=-")
    psbt.fields("redeemScript with non-witness UTXO does not match the script", "70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f618765000000220202dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d7483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01010304010000000104475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752af2206029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f10d90c6a4f000000800000008000000080220602dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d710d90c6a4f0000008000000080010000800001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8872202023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e73473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d2010103040100000001042200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b2028903010547522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae2206023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7310d90c6a4f000000800000008003000080220603089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc10d90c6a4f00000080000000800200008000220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000", "wu=-,ps=1,sh=1,d=2,d1=d90c6a4f@2147483648/2147483648/2147483648,ik=-,ks=-,td=0,td1=-;wu=0:200000000:a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e887,ps=1,sh=1,d=2,d1=d90c6a4f@2147483648/2147483648/2147483651,ik=-,ks=-,td=0,td1=-|od=1,od1=d90c6a4f@2147483648/2147483648/2147483652,oik=-,otd=0,otd1=-;od=1,od1=d90c6a4f@2147483648/2147483648/2147483653,oik=-,otd=0,otd1=-")
    psbt.fields("redeemScript with witness UTXO does not match the scriptPubK", "70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f618765000000220202dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d7483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01010304010000000104475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae2206029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f10d90c6a4f000000800000008000000080220602dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d710d90c6a4f0000008000000080010000800001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8872202023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e73473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d2010103040100000001042200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b2028900010547522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae2206023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7310d90c6a4f000000800000008003000080220603089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc10d90c6a4f00000080000000800200008000220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000", "wu=-,ps=1,sh=1,d=2,d1=d90c6a4f@2147483648/2147483648/2147483648,ik=-,ks=-,td=0,td1=-;wu=0:200000000:a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e887,ps=1,sh=1,d=2,d1=d90c6a4f@2147483648/2147483648/2147483651,ik=-,ks=-,td=0,td1=-|od=1,od1=d90c6a4f@2147483648/2147483648/2147483652,oik=-,otd=0,otd1=-;od=1,od1=d90c6a4f@2147483648/2147483648/2147483653,oik=-,otd=0,otd1=-")
    psbt.fields("witnessScript with witness UTXO does not match the redeemScr", "70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f618765000000220202dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d7483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01010304010000000104475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae2206029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f10d90c6a4f000000800000008000000080220602dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d710d90c6a4f0000008000000080010000800001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8872202023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e73473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d2010103040100000001042200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b2028903010547522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ad2206023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7310d90c6a4f000000800000008003000080220603089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc10d90c6a4f00000080000000800200008000220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000", "wu=-,ps=1,sh=1,d=2,d1=d90c6a4f@2147483648/2147483648/2147483648,ik=-,ks=-,td=0,td1=-;wu=0:200000000:a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e887,ps=1,sh=1,d=2,d1=d90c6a4f@2147483648/2147483648/2147483651,ik=-,ks=-,td=0,td1=-|od=1,od1=d90c6a4f@2147483648/2147483648/2147483652,oik=-,otd=0,otd1=-;od=1,od1=d90c6a4f@2147483648/2147483648/2147483653,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2TR key only input with internal key and its ", "70736274ff010052020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff0148e6052a01000000160014768e1eeb4cf420866033f80aceff0f9720744969000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a07572116fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2321900772b2da75600008001000080000000800100000000000000011720fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232002202036b772a6db74d8753c98a827958de6c78ab3312109f37d3e0304484242ece73d818772b2da7540000800100008000000080000000000000000000", "wu=1:705032704:51205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757,ps=0,sh=-,d=0,d1=-,ik=fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232,ks=-,td=1,td1=0#772b2da7@2147483734/2147483649/2147483648/1/0|od=1,od1=772b2da7@2147483732/2147483649/2147483648/0/0,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2TR key only input with internal key, its der", "70736274ff010052020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff0148e6052a01000000160014768e1eeb4cf420866033f80aceff0f9720744969000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757011340bb53ec917bad9d906af1ba87181c48b86ace5aae2b53605a725ca74625631476fc6f5baedaf4f2ee0f477f36f58f3970d5b8273b7e497b97af2e3f125c97af342116fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2321900772b2da75600008001000080000000800100000000000000011720fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232002202036b772a6db74d8753c98a827958de6c78ab3312109f37d3e0304484242ece73d818772b2da7540000800100008000000080000000000000000000", "wu=1:705032704:51205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757,ps=0,sh=-,d=0,d1=-,ik=fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232,ks=64,td=1,td1=0#772b2da7@2147483734/2147483649/2147483648/1/0|od=1,od1=772b2da7@2147483732/2147483649/2147483648/0/0,oik=-,otd=0,otd1=-")
    psbt.fields("PSBT with one P2TR key only output with internal key and its", "70736274ff01005e020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff0148e6052a0100000022512083698e458c6664e1595d75da2597de1e22ee97d798e706c4c0a4b5a9823cd743000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a07572116fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2321900772b2da75600008001000080000000800100000000000000011720fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232000105201124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e67121071124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e6711900772b2da7560000800100008000000080000000000500000000", "wu=1:705032704:51205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757,ps=0,sh=-,d=0,d1=-,ik=fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232,ks=-,td=1,td1=0#772b2da7@2147483734/2147483649/2147483648/1/0|od=0,od1=-,oik=1124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e671,otd=1,otd1=0#772b2da7@2147483734/2147483649/2147483648/0/5")
    psbt.fields("PSBT with one P2TR script path only input with dummy interna", "70736274ff01005e02000000019bd48765230bf9a72e662001f972556e54f0c6f97feb56bcb5600d817f6995260100000000ffffffff0148e6052a0100000022512083698e458c6664e1595d75da2597de1e22ee97d798e706c4c0a4b5a9823cd743000000000001012b00f2052a01000000225120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b6926215c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac06f7d62059e9497a1a4a267569d9876da60101aff38e3529b9b939ce7f91ae970115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f823202cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2acc04215c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac097c6e6fea5ff714ff5724499990810e406e98aa10f5bf7e5f6784bc1d0a9a6ce23204320b0bf16f011b53ea7be615924aa7f27e5d29ad20ea1155d848676c3bad1b2acc06215c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b09115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f82320fa0f7a3cef3b1d0c0a6ce7d26e17ada0b2e5c92d19efad48b41859cb8a451ca9acc021162cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d23901cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b09772b2da7560000800100008002000080000000000000000021164320b0bf16f011b53ea7be615924aa7f27e5d29ad20ea1155d848676c3bad1b23901115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f8772b2da75600008001000080010000800000000000000000211650929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac005007c461e5d2116fa0f7a3cef3b1d0c0a6ce7d26e17ada0b2e5c92d19efad48b41859cb8a451ca939016f7d62059e9497a1a4a267569d9876da60101aff38e3529b9b939ce7f91ae970772b2da7560000800100008003000080000000000000000001172050929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0011820f0362e2f75a6f420a5bde3eb221d96ae6720cf25f81890c95b1d775acb515e65000105201124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e67121071124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e6711900772b2da7560000800100008000000080000000000500000000", "wu=1:705032704:5120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b692,ps=0,sh=-,d=0,d1=-,ik=50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0,ks=-,td=4,td1=1#772b2da7@2147483734/2147483649/2147483650/0/0|od=0,od1=-,oik=1124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e671,otd=1,otd1=0#772b2da7@2147483734/2147483649/2147483648/0/5")
    psbt.fields("PSBT with one P2TR script path only output with dummy intern", "70736274ff01005e020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff0148e6052a010000002251200a8cbdc86de1ce1c0f9caeb22d6df7ced3683fe423e05d1e402a879341d6f6f5000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a07572116fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2321900772b2da75600008001000080000000800100000000000000011720fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2320001052050929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac001066f02c02220736e572900fe1252589a2143c8f3c79f71a0412d2353af755e9701c782694a02ac02c02220631c5f3b5832b8fbdebfb19704ceeb323c21f40f7a24f43d68ef0cc26b125969ac01c0222044faa49a0338de488c8dfffecdfb6f329f380bd566ef20c8df6d813eab1c4273ac210744faa49a0338de488c8dfffecdfb6f329f380bd566ef20c8df6d813eab1c42733901f06b798b92a10ed9a9d0bbfd3af173a53b1617da3a4159ca008216cd856b2e0e772b2da75600008001000080010000800000000003000000210750929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac005007c461e5d2107631c5f3b5832b8fbdebfb19704ceeb323c21f40f7a24f43d68ef0cc26b125969390118ace409889785e0ea70ceebb8e1ca892a7a78eaede0f2e296cf435961a8f4ca772b2da756000080010000800200008000000000030000002107736e572900fe1252589a2143c8f3c79f71a0412d2353af755e9701c782694a02390129a5b4915090162d759afd3fe0f93fa3326056d0b4088cb933cae7826cb8d82c772b2da7560000800100008003000080000000000300000000", "wu=1:705032704:51205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757,ps=0,sh=-,d=0,d1=-,ik=fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232,ks=-,td=1,td1=0#772b2da7@2147483734/2147483649/2147483648/1/0|od=0,od1=-,oik=50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0,otd=4,otd1=1#772b2da7@2147483734/2147483649/2147483649/0/3")
    psbt.fields("PSBT with one P2TR script path only input with dummy interna", "70736274ff01005e02000000019bd48765230bf9a72e662001f972556e54f0c6f97feb56bcb5600d817f6995260100000000ffffffff0148e6052a0100000022512083698e458c6664e1595d75da2597de1e22ee97d798e706c4c0a4b5a9823cd743000000000001012b00f2052a01000000225120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b69241142cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b0940bf818d9757d6ffeb538ba057fb4c1fc4e0f5ef186e765beb564791e02af5fd3d5e2551d4e34e33d86f276b82c99c79aed3f0395a081efcd2cc2c65dd7e693d7941144320b0bf16f011b53ea7be615924aa7f27e5d29ad20ea1155d848676c3bad1b2115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f840e1f1ab6fabfa26b236f21833719dc1d428ab768d80f91f9988d8abef47bfb863bb1f2a529f768c15f00ce34ec283cdc07e88f8428be28f6ef64043c32911811a4114fa0f7a3cef3b1d0c0a6ce7d26e17ada0b2e5c92d19efad48b41859cb8a451ca96f7d62059e9497a1a4a267569d9876da60101aff38e3529b9b939ce7f91ae97040ec1f0379206461c83342285423326708ab031f0da4a253ee45aafa5b8c92034d8b605490f8cd13e00f989989b97e215faa36f12dee3693d2daccf3781c1757f66215c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac06f7d62059e9497a1a4a267569d9876da60101aff38e3529b9b939ce7f91ae970115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f823202cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d2acc04215c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac097c6e6fea5ff714ff5724499990810e406e98aa10f5bf7e5f6784bc1d0a9a6ce23204320b0bf16f011b53ea7be615924aa7f27e5d29ad20ea1155d848676c3bad1b2acc06215c150929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b09115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f82320fa0f7a3cef3b1d0c0a6ce7d26e17ada0b2e5c92d19efad48b41859cb8a451ca9acc021162cb13ac68248de806aa6a3659cf3c03eb6821d09c8114a4e868febde865bb6d23901cd970e15f53fc0c82f950fd560ffa919b76172be017368a89913af074f400b09772b2da7560000800100008002000080000000000000000021164320b0bf16f011b53ea7be615924aa7f27e5d29ad20ea1155d848676c3bad1b23901115f2e490af7cc45c4f78511f36057ce5c5a5c56325a29fb44dfc203f356e1f8772b2da75600008001000080010000800000000000000000211650929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac005007c461e5d2116fa0f7a3cef3b1d0c0a6ce7d26e17ada0b2e5c92d19efad48b41859cb8a451ca939016f7d62059e9497a1a4a267569d9876da60101aff38e3529b9b939ce7f91ae970772b2da7560000800100008003000080000000000000000001172050929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0011820f0362e2f75a6f420a5bde3eb221d96ae6720cf25f81890c95b1d775acb515e65000105201124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e67121071124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e6711900772b2da7560000800100008000000080000000000500000000", "wu=1:705032704:5120c2247efbfd92ac47f6f40b8d42d169175a19fa9fa10e4a25d7f35eb4dd85b692,ps=0,sh=-,d=0,d1=-,ik=50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0,ks=-,td=4,td1=1#772b2da7@2147483734/2147483649/2147483650/0/0|od=0,od1=-,oik=1124da7aec92ccd06c954562647f437b138b95721a84be2bf2276bbddab3e671,otd=1,otd1=0#772b2da7@2147483734/2147483649/2147483648/0/5")
    psbt.sign("70736274ff010052020000000127744ababf3027fe0d6cf23a96eee2efb188ef52301954585883e69b6624b2420000000000ffffffff0148e6052a01000000160014768e1eeb4cf420866033f80aceff0f9720744969000000000001012b00f2052a010000002251205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a07572116fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa2321900772b2da75600008001000080000000800100000000000000011720fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232002202036b772a6db74d8753c98a827958de6c78ab3312109f37d3e0304484242ece73d818772b2da7540000800100008000000080000000000000000000", "wu=1:705032704:51205a2c2cf5b52cf31f83ad2e8da63ff03183ecd8f609c7510ae8a48e03910a0757,ps=0,sh=-,d=0,d1=-,ik=fe349064c98d6e2a853fa3c9b12bd8b304a19c195c60efa7ee2393046d3fa232,ks=64,td=1,td1=0#772b2da7@2147483734/2147483649/2147483648/1/0|od=1,od1=772b2da7@2147483732/2147483649/2147483648/0/0,oik=-,otd=0,otd1=-")
    seg.valid("BC1QW508D6QEJXTDG4Y5R3ZARVARY0C5XW7KV8F3T4", Addr.Main{}, "0014751e76e8199196d454941c45d1b3a323f1433bd6")
    seg.valid("tb1qrp33g0q5c5txsp9arysrx4k6zdkfs4nce4xj0gdcccefvpysxf3q0sl5k7", Addr.Test{}, "00201863143c14c5166804bd19203356da136c985678cd4d27a1b8c6329604903262")
    seg.valid("bc1pw508d6qejxtdg4y5r3zarvary0c5xw7kw508d6qejxtdg4y5r3zarvary0c5xw7kt5nd6y", Addr.Main{}, "5128751e76e8199196d454941c45d1b3a323f1433bd6751e76e8199196d454941c45d1b3a323f1433bd6")
    seg.valid("BC1SW50QGDZ25J", Addr.Main{}, "6002751e")
    seg.valid("bc1zw508d6qejxtdg4y5r3zarvaryvaxxpcs", Addr.Main{}, "5210751e76e8199196d454941c45d1b3a323")
    seg.valid("tb1qqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesrxh6hy", Addr.Test{}, "0020000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433")
    seg.valid("tb1pqqqqp399et2xygdj5xreqhjjvcmzhxw4aywxecjdzew6hylgvsesf3hn0c", Addr.Test{}, "5120000000c4a5cad46221b2a187905e5266362b99d5e91c6ce24d165dab93e86433")
    seg.valid("bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0", Addr.Main{}, "512079be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")
    seg.invalid("tc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq5zuyut")
    seg.invalid("bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqh2y7hd")
    seg.invalid("tb1z0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqglt7rf")
    seg.invalid("BC1S0XLXVLHEMJA6C4DQV22UAPCTQUPFHLXM9H8Z3K2E72Q4K9HCZ7VQ54WELL")
    seg.invalid("bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kemeawh")
    seg.invalid("tb1q0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq24jc47")
    seg.invalid("bc1p38j9r5y49hruaue7wxjce0updqjuyyx0kh56v8s25huc6995vvpql3jow4")
    seg.invalid("BC130XLXVLHEMJA6C4DQV22UAPCTQUPFHLXM9H8Z3K2E72Q4K9HCZ7VQ7ZWS8R")
    seg.invalid("bc1pw5dgrnzv")
    seg.invalid("bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7v8n0nx0muaewav253zgeav")
    seg.invalid("BC1QR508D6QEJXTDG4Y5R3ZARVARYV98GJ9P")
    seg.invalid("tb1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vq47Zagq")
    seg.invalid("bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7v07qwwzcrf")
    seg.invalid("tb1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vpggkg4j")
    seg.invalid("bc1gmk9yu")
    p2pkh.case("1BvBMSEYstWetqTFn5Au4m4GFg7xJaNVN2", Addr.Main{}, Addr.Test{}, "77bff20c60e522dfaa3350c39b030a5d004e839a", "f415766b")
    p2pkh.case("mipcBbFg9gMiCh81Kj8tqqdgoZub1ZJRfn", Addr.Test{}, Addr.Main{}, "243f1394f44554f4ce3fd68649c19adc483ce924", "bbde2151")
    p2pkh.case("1111111111111111111114oLvT2", Addr.Main{}, Addr.Test{}, "0000000000000000000000000000000000000000", "94a00911")
    addr.case(Addr.Main{}, Addr.P2PKH{octs("77bff20c60e522dfaa3350c39b030a5d004e839a")}, "1BvBMSEYstWetqTFn5Au4m4GFg7xJaNVN2")
    addr.case(Addr.Main{}, Addr.P2WPKH{octs("751e76e8199196d454941c45d1b3a323f1433bd6")}, "bc1qw508d6qejxtdg4y5r3zarvary0c5xw7kv8f3t4")
    addr.case(Addr.Main{}, Addr.P2TR{octs("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")}, "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0")
    addr.bad(Addr.Main{}, "1BvBMSEYstWetqTFn5Au4m4GFg7xJaNVN3")
    addr.bad(Addr.Test{}, "1BvBMSEYstWetqTFn5Au4m4GFg7xJaNVN2")
    wif.case(Addr.Main{}, "0c28fca386c7a227600b2fe50b7cae11ec86d3bf1fbe471be89827e19d72aa1d", "KwdMAjGmerYanjeui5SHS7JkmpZvVipYvB2LJGU1ZxJwYvP98617")
    wif.case(Addr.Test{}, "0c28fca386c7a227600b2fe50b7cae11ec86d3bf1fbe471be89827e19d72aa1d", "cMzLdeGd5vEqxB8B6VFQoRopQ3sLAAvEzDAoQgvX54xwofSWj1fx")
    addr.case(Addr.Main{}, Addr.P2TR{octs("53a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dda343")}, "bc1p2wsldez5mud2yam29q22wgfh9439spgduvct83k3pm50fcxa5dps59h4z5")
    addr.case(Addr.Main{}, Addr.P2TR{octs("147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f3ea3")}, "bc1pz37fc4cn9ah8anwm4xqqhvxygjf9rjf2resrw8h8w4tmvcs0863sa2e586")
    addr.case(Addr.Main{}, Addr.P2TR{octs("e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5450e")}, "bc1punvppl2stp38f7kwv2u2spltjuvuaayuqsthe34hd2dyy5w4g58qqfuag5")
    addr.case(Addr.Main{}, Addr.P2TR{octs("712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b17df5")}, "bc1pwyjywgrd0ffr3tx8laflh6228dj98xkjj8rum0zfpd6h0e930h6saqxrrm")
    addr.case(Addr.Main{}, Addr.P2TR{octs("77e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050ab220")}, "bc1pwl3s54fzmk0cjnpl3w9af39je7pv5ldg504x5guk2hpecpg2kgsqaqstjq")
    addr.case(Addr.Main{}, Addr.P2TR{octs("91b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc21783605")}, "bc1pjxmy65eywgafs5tsunw95ruycpqcqnev6ynxp7jaasylcgtcxczs6n332e")
    addr.case(Addr.Main{}, Addr.P2TR{octs("75169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907b831")}, "bc1pw5tf7sqp4f50zka7629jrr036znzew70zxyvvej3zrpf8jg8hqcssyuewe")
    bip39.case("00000000000000000000000000000000", "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about", "c55257c360c07c72029aebc1b53c05ed0362ada38ead3e3e9efa3708e53495531f09a6987599d18264c1e1c92f2cf141630c7a3c4ab7c81b2f001698e7463b04")
    bip39.case("7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f", "legal winner thank year wave sausage worth useful legal winner thank yellow", "2e8905819b8723fe2c1d161860e5ee1830318dbf49a83bd451cfb8440c28bd6fa457fe1296106559a3c80937a1c1069be3a3a5bd381ee6260e8d9739fce1f607")
    bip39.case("80808080808080808080808080808080", "letter advice cage absurd amount doctor acoustic avoid letter advice cage above", "d71de856f81a8acc65e6fc851a38d4d7ec216fd0796d0a6827a3ad6ed5511a30fa280f12eb2e47ed2ac03b5c462a0358d18d69fe4f985ec81778c1b370b652a8")
    bip39.case("ffffffffffffffffffffffffffffffff", "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo wrong", "ac27495480225222079d7be181583751e86f571027b0497b5b5d11218e0a8a13332572917f0f8e5a589620c6f15b11c61dee327651a14c34e18231052e48c069")
    bip39.case("000000000000000000000000000000000000000000000000", "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon agent", "035895f2f481b1b0f01fcf8c289c794660b289981a78f8106447707fdd9666ca06da5a9a565181599b79f53b844d8a71dd9f439c52a3d7b3e8a79c906ac845fa")
    bip39.case("7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f", "legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth useful legal will", "f2b94508732bcbacbcc020faefecfc89feafa6649a5491b8c952cede496c214a0c7b3c392d168748f2d4a612bada0753b52a1c7ac53c1e93abd5c6320b9e95dd")
    bip39.case("808080808080808080808080808080808080808080808080", "letter advice cage absurd amount doctor acoustic avoid letter advice cage absurd amount doctor acoustic avoid letter always", "107d7c02a5aa6f38c58083ff74f04c607c2d2c0ecc55501dadd72d025b751bc27fe913ffb796f841c49b1d33b610cf0e91d3aa239027f5e99fe4ce9e5088cd65")
    bip39.case("ffffffffffffffffffffffffffffffffffffffffffffffff", "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo when", "0cd6e5d827bb62eb8fc1e262254223817fd068a74b5b449cc2f667c3f1f985a76379b43348d952e2265b4cd129090758b3e3c2c49103b5051aac2eaeb890a528")
    bip39.case("0000000000000000000000000000000000000000000000000000000000000000", "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon art", "bda85446c68413707090a52022edd26a1c9462295029f2e60cd7c4f2bbd3097170af7a4d73245cafa9c3cca8d561a7c3de6f5d4a10be8ed2a5e608d68f92fcc8")
    bip39.case("7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f", "legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth title", "bc09fca1804f7e69da93c2f2028eb238c227f2e9dda30cd63699232578480a4021b146ad717fbb7e451ce9eb835f43620bf5c514db0f8add49f5d121449d3e87")
    bip39.case("8080808080808080808080808080808080808080808080808080808080808080", "letter advice cage absurd amount doctor acoustic avoid letter advice cage absurd amount doctor acoustic avoid letter advice cage absurd amount doctor acoustic bless", "c0c519bd0e91a2ed54357d9d1ebef6f5af218a153624cf4f2da911a0ed8f7a09e2ef61af0aca007096df430022f7a2b6fb91661a9589097069720d015e4e982f")
    bip39.case("ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff", "zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo zoo vote", "dd48c104698c30cfe2b6142103248622fb7bb0ff692eebb00089b32d22484e1613912f0a5b694407be899ffd31ed3992c456cdf60f5d4564b8ba3f05a69890ad")
    bip39.case("9e885d952ad362caeb4efe34a8e91bd2", "ozone drill grab fiber curtain grace pudding thank cruise elder eight picnic", "274ddc525802f7c828d8ef7ddbcdc5304e87ac3535913611fbbfa986d0c9e5476c91689f9c8a54fd55bd38606aa6a8595ad213d4c9c9f9aca3fb217069a41028")
    bip39.case("6610b25967cdcca9d59875f5cb50b0ea75433311869e930b", "gravity machine north sort system female filter attitude volume fold club stay feature office ecology stable narrow fog", "628c3827a8823298ee685db84f55caa34b5cc195a778e52d45f59bcf75aba68e4d7590e101dc414bc1bbd5737666fbbef35d1f1903953b66624f910feef245ac")
    bip39.case("68a79eaca2324873eacc50cb9c6eca8cc68ea5d936f98787c60c7ebc74e6ce7c", "hamster diagram private dutch cause delay private meat slide toddler razor book happy fancy gospel tennis maple dilemma loan word shrug inflict delay length", "64c87cde7e12ecf6704ab95bb1408bef047c22db4cc7491c4271d170a1b213d20b385bc1588d9c7b38f1b39d415665b8a9030c9ec653d75e65f847d8fc1fc440")
    bip39.case("c0ba5a8e914111210f2bd131f3d5e08d", "scheme spot photo card baby mountain device kick cradle pact join borrow", "ea725895aaae8d4c1cf682c1bfd2d358d52ed9f0f0591131b559e2724bb234fca05aa9c02c57407e04ee9dc3b454aa63fbff483a8b11de949624b9f1831a9612")
    bip39.case("6d9be1ee6ebd27a258115aad99b7317b9c8d28b6d76431c3", "horn tenant knee talent sponsor spell gate clip pulse soap slush warm silver nephew swap uncle crack brave", "fd579828af3da1d32544ce4db5c73d53fc8acc4ddb1e3b251a31179cdb71e853c56d2fcb11aed39898ce6c34b10b5382772db8796e52837b54468aeb312cfc3d")
    bip39.case("9f6a2878b2520799a44ef18bc7df394e7061a224d2c33cd015b157d746869863", "panda eyebrow bullet gorilla call smoke muffin taste mesh discover soft ostrich alcohol speed nation flash devote level hobby quick inner drive ghost inside", "72be8e052fc4919d2adf28d5306b5474b0069df35b02303de8c1729c9538dbb6fc2d731d5f832193cd9fb6aeecbc469594a70e3dd50811b5067f3b88b28c3e8d")
    bip39.case("23db8160a31d3e0dca3688ed941adbf3", "cat swing flag economy stadium alone churn speed unique patch report train", "deb5f45449e615feff5640f2e49f933ff51895de3b4381832b3139941c57b59205a42480c52175b6efcffaa58a2503887c1e8b363a707256bdd2b587b46541f5")
    bip39.case("8197a4a47f0425faeaa69deebc05ca29c0a5b5cc76ceacc0", "light rule cinnamon wrap drastic word pride squirrel upgrade then income fatal apart sustain crack supply proud access", "4cbdff1ca2db800fd61cae72a57475fdc6bab03e441fd63f96dabd1f183ef5b782925f00105f318309a7e9c3ea6967c7801e46c8a58082674c860a37b93eda02")
    bip39.case("066dca1a2bb7e8a1db2832148ce9933eea0f3ac9548d793112d9a95c9407efad", "all hour make first leader extend hole alien behind guard gospel lava path output census museum junior mass reopen famous sing advance salt reform", "26e975ec644423f4a4c4f4215ef09b4bd7ef924e85d1d17c4cf3f136c2863cf6df0a475045652c57eb5fb41513ca2a2d67722b77e954b4b3fc11f7590449191d")
    bip39.case("f30f8c1da665478f49b001d94c5fc452", "vessel ladder alter error federal sibling chat ability sun glass valve picture", "2aaa9242daafcee6aa9d7269f17d4efe271e1b9a529178d7dc139cd18747090bf9d60295d0ce74309a78852a9caadf0af48aae1c6253839624076224374bc63f")
    bip39.case("c10ec20dc3cd9f652c7fac2f1230f7a3c828389a14392f05", "scissors invite lock maple supreme raw rapid void congress muscle digital elegant little brisk hair mango congress clump", "7b4a10be9d98e6cba265566db7f136718e1398c71cb581e1b2f464cac1ceedf4f3e274dc270003c670ad8d02c4558b2f8e39edea2775c9e232c7cb798b069e88")
    bip39.case("f585c11aec520db57dd353c69554b21a89b20fb0650966fa0a9d6f74fd989d8f", "void come effort suffer camp survey warrior heavy shoot primary clutch crush open amazing screen patrol group space point ten exist slush involve unfold", "01f5bced59dec48e362f2c45b5de68b9fd6c92c6634f44d6d40aab69056506f0e35524a518034ddc1192e1dacd32c1ed3eaa3c3b131c88ed8e7e54c49a5d0998")
    bip39.bad("abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon")
    bip39.bad("abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon  about")
    bip39.bad("abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about")
    bip39.bad("abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon zzzz")
    bip39.bad(" abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about")
    r1 : Result<&1, &1, U32 & String, String> <- Btc.mnemonic(octs("00000000000000000000000000000000ff"))
    same("bip39 refuses 17 octets", "fail bip39: entropy must be 16, 20, 24, 28, or 32 octets", text.of(r1))
    s1 : Result<&1, &1, U32 & String, Bytes.Bytes> <- Btc.mnemonic.seed("abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about", "caf\u{e9}")
    s2 : Result<&1, &1, U32 & String, Bytes.Bytes> <- Btc.mnemonic.seed("abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about", "cafe\u{301}")
    same("bip39 passphrase NFC and NFD give one seed", seed.show(s1), seed.show(s2))
    jp.case("0", "\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{304A}\u{305E}\u{3089}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "a262d6fb6122ecf45be09c50492b31f92e9beb7d9a845987a02cefda57a15f9c467a17872029a9e92299b5cbdf306e3a0ee620245cbd508959b6cb7ca637bd55", "xprv9s21ZrQH143K258jAiWPAM6JYT9hLA91MV3AZUKfxmLZJCjCHeSjBvMbDy8C1mJ2FL5ytExyS97FAe6pQ6SD5Jt9SwHaLorA8i5Eojokfo1")
    jp.case("1", "\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{304D}\u{3060}\u{3044}\u{3000}\u{307B}\u{3093}\u{3084}\u{304F}\u{3000}\u{308F}\u{304B}\u{3059}\u{3000}\u{308A}\u{304F}\u{3064}\u{3000}\u{3070}\u{3044}\u{304B}\u{3000}\u{308D}\u{305B}\u{3093}\u{3000}\u{3084}\u{3061}\u{3093}\u{3000}\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{304D}\u{3060}\u{3044}\u{3000}\u{307B}\u{3093}\u{3084}\u{304F}\u{3000}\u{308F}\u{304B}\u{3081}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "aee025cbe6ca256862f889e48110a6a382365142f7d16f2b9545285b3af64e542143a577e9c144e101a6bdca18f8d97ec3366ebf5b088b1c1af9bc31346e60d9", "xprv9s21ZrQH143K3ra1D6uGQyST9UqtUscH99GK8MBh5RrgPkrQo83QG4o6H2YktwSKvoZRVXDQZQrSyCDpHdA2j8i3PW5M9LkauaaTKwym1Wf")
    jp.case("2", "\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3042}\u{307E}\u{3069}\u{3000}\u{304A}\u{304A}\u{3046}\u{3000}\u{3042}\u{3053}\u{304C}\u{308C}\u{308B}\u{3000}\u{3044}\u{304F}\u{3076}\u{3093}\u{3000}\u{3051}\u{3044}\u{3051}\u{3093}\u{3000}\u{3042}\u{305F}\u{3048}\u{308B}\u{3000}\u{3044}\u{3088}\u{304F}\u{3000}\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3042}\u{307E}\u{3069}\u{3000}\u{304A}\u{304A}\u{3046}\u{3000}\u{3042}\u{304B}\u{3061}\u{3083}\u{3093}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "e51736736ebdf77eda23fa17e31475fa1d9509c78f1deb6b4aacfbd760a7e2ad769c714352c95143b5c1241985bcb407df36d64e75dd5a2b78ca5d2ba82a3544", "xprv9s21ZrQH143K2aDKfG8hpfvRXzANmyBQWoqoUXWaSwVZcKtnmX5xTVkkHAdD9yykuuBcagjCFK6iLcBdHHxXC1g3TT9xHSu4PW6SRf3KvVy")
    jp.case("3", "\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308D}\u{3093}\u{3076}\u{3093}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "4cd2ef49b479af5e1efbbd1e0bdc117f6a29b1010211df4f78e2ed40082865793e57949236c43b9fe591ec70e5bb4298b8b71dc4b267bb96ed4ed282c8f7761c", "xprv9s21ZrQH143K4WxYzpW3izjoq6e51NSZgN6AHxoKxZStsxBvtxuQDxPyvb8o4pSbxYPCyJGKewMxrHWvTBY6WEFX4svSzB2ezmatzzJW9wi")
    jp.case("4", "\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3089}\u{3044}\u{3050}\u{307E}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "d99e8f1ce2d4288d30b9c815ae981edd923c01aa4ffdc5dee1ab5fe0d4a3e13966023324d119105aff266dac32e5cd11431eeca23bbd7202ff423f30d6776d69", "xprv9s21ZrQH143K2pqcK1QdBVm9r4gL4yQX6KFTqHWctvfZa9Wjhxow63ZGpSB27mVo1BBH4D1NoTo3gVAHAeqmhm5Z9SuC8xJmFYBFz978rza")
    jp.case("5", "\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{304D}\u{3060}\u{3044}\u{3000}\u{307B}\u{3093}\u{3084}\u{304F}\u{3000}\u{308F}\u{304B}\u{3059}\u{3000}\u{308A}\u{304F}\u{3064}\u{3000}\u{3070}\u{3044}\u{304B}\u{3000}\u{308D}\u{305B}\u{3093}\u{3000}\u{3084}\u{3061}\u{3093}\u{3000}\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{304D}\u{3060}\u{3044}\u{3000}\u{307B}\u{3093}\u{3084}\u{304F}\u{3000}\u{308F}\u{304B}\u{3059}\u{3000}\u{308A}\u{304F}\u{3064}\u{3000}\u{3070}\u{3044}\u{304B}\u{3000}\u{308D}\u{305B}\u{3093}\u{3000}\u{3084}\u{3061}\u{3093}\u{3000}\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{3044}\u{304E}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "eaaf171efa5de4838c758a93d6c86d2677d4ccda4a064a7136344e975f91fe61340ec8a615464b461d67baaf12b62ab5e742f944c7bd4ab6c341fbafba435716", "xprv9s21ZrQH143K34NWKwHe5cBVDYuoKZ6iiqWczDMwGA9Ut57iCCTksDTnxE5AH3qHHvfcgwpRhyj4G7Y6FEewjVoQqq4gHN6CetyFdd3q4CR")
    jp.case("6", "\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3042}\u{307E}\u{3069}\u{3000}\u{304A}\u{304A}\u{3046}\u{3000}\u{3042}\u{3053}\u{304C}\u{308C}\u{308B}\u{3000}\u{3044}\u{304F}\u{3076}\u{3093}\u{3000}\u{3051}\u{3044}\u{3051}\u{3093}\u{3000}\u{3042}\u{305F}\u{3048}\u{308B}\u{3000}\u{3044}\u{3088}\u{304F}\u{3000}\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3042}\u{307E}\u{3069}\u{3000}\u{304A}\u{304A}\u{3046}\u{3000}\u{3042}\u{3053}\u{304C}\u{308C}\u{308B}\u{3000}\u{3044}\u{304F}\u{3076}\u{3093}\u{3000}\u{3051}\u{3044}\u{3051}\u{3093}\u{3000}\u{3042}\u{305F}\u{3048}\u{308B}\u{3000}\u{3044}\u{3088}\u{304F}\u{3000}\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3044}\u{304D}\u{306A}\u{308A}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "aec0f8d3167a10683374c222e6e632f2940c0826587ea0a73ac5d0493b6a632590179a6538287641a9fc9df8e6f24e01bf1be548e1f74fd7407ccd72ecebe425", "xprv9s21ZrQH143K4RABcYmYKbZybgJrvpcnricsuNaZvsGVo7pupfELFY6TJw5G5XVswQodBzaRtfPkTi6aVCmC349A3yYzAZLfT7emP8m1RFX")
    jp.case("7", "\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308A}\u{3093}\u{3054}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "f0f738128a65b8d1854d68de50ed97ac1831fc3a978c569e415bbcb431a6a671d4377e3b56abd518daa861676c4da75a19ccb41e00c37d086941e471a4374b95", "xprv9s21ZrQH143K2ThaKxBDxUByy4gNwULJyqKQzZXyF3aLyGdknnP18KvKVZwCvBJGXaAsKd7oh2ypLbjyDn4bDY1iiSPvNkKsVAGQGj7G3PZ")
    jp.case("8", "\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3042}\u{3044}\u{3053}\u{304F}\u{3057}\u{3093}\u{3000}\u{3044}\u{3063}\u{3066}\u{3044}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "23f500eec4a563bf90cfda87b3e590b211b959985c555d17e88f46f7183590cd5793458b094a4dccc8f05807ec7bd2d19ce269e20568936a751f6f1ec7c14ddd", "xprv9s21ZrQH143K3skSyXVw9CTTUHgKnsysvKiJw9MQjvTSY6ysTk4sFz58htMAcqHrjLdnUhqxRtmRy5AMJyWGeuQrDGSSfmcNh7cbfnrbDty")
    jp.case("9", "\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{304D}\u{3060}\u{3044}\u{3000}\u{307B}\u{3093}\u{3084}\u{304F}\u{3000}\u{308F}\u{304B}\u{3059}\u{3000}\u{308A}\u{304F}\u{3064}\u{3000}\u{3070}\u{3044}\u{304B}\u{3000}\u{308D}\u{305B}\u{3093}\u{3000}\u{3084}\u{3061}\u{3093}\u{3000}\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{304D}\u{3060}\u{3044}\u{3000}\u{307B}\u{3093}\u{3084}\u{304F}\u{3000}\u{308F}\u{304B}\u{3059}\u{3000}\u{308A}\u{304F}\u{3064}\u{3000}\u{3070}\u{3044}\u{304B}\u{3000}\u{308D}\u{305B}\u{3093}\u{3000}\u{3084}\u{3061}\u{3093}\u{3000}\u{305D}\u{3064}\u{3046}\u{3000}\u{308C}\u{304D}\u{3060}\u{3044}\u{3000}\u{307B}\u{3093}\u{3084}\u{304F}\u{3000}\u{308F}\u{304B}\u{3059}\u{3000}\u{308A}\u{304F}\u{3064}\u{3000}\u{3070}\u{3044}\u{304B}\u{3000}\u{308D}\u{305B}\u{3093}\u{3000}\u{307E}\u{3093}\u{304D}\u{3064}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "cd354a40aa2e241e8f306b3b752781b70dfd1c69190e510bc1297a9c5738e833bcdc179e81707d57263fb7564466f73d30bf979725ff783fb3eb4baa86560b05", "xprv9s21ZrQH143K2y9p1D6KuxqypMjbiBKkiALERahpxvb46x9giqkvmv5KxGvGJZG2mdcMunmHaazYyEqYmkx9SnfndimSmgJv5EL24X1DGqV")
    jp.case("10", "\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3042}\u{307E}\u{3069}\u{3000}\u{304A}\u{304A}\u{3046}\u{3000}\u{3042}\u{3053}\u{304C}\u{308C}\u{308B}\u{3000}\u{3044}\u{304F}\u{3076}\u{3093}\u{3000}\u{3051}\u{3044}\u{3051}\u{3093}\u{3000}\u{3042}\u{305F}\u{3048}\u{308B}\u{3000}\u{3044}\u{3088}\u{304F}\u{3000}\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3042}\u{307E}\u{3069}\u{3000}\u{304A}\u{304A}\u{3046}\u{3000}\u{3042}\u{3053}\u{304C}\u{308C}\u{308B}\u{3000}\u{3044}\u{304F}\u{3076}\u{3093}\u{3000}\u{3051}\u{3044}\u{3051}\u{3093}\u{3000}\u{3042}\u{305F}\u{3048}\u{308B}\u{3000}\u{3044}\u{3088}\u{304F}\u{3000}\u{305D}\u{3068}\u{3065}\u{3089}\u{3000}\u{3042}\u{307E}\u{3069}\u{3000}\u{304A}\u{304A}\u{3046}\u{3000}\u{3042}\u{3053}\u{304C}\u{308C}\u{308B}\u{3000}\u{3044}\u{304F}\u{3076}\u{3093}\u{3000}\u{3051}\u{3044}\u{3051}\u{3093}\u{3000}\u{3042}\u{305F}\u{3048}\u{308B}\u{3000}\u{3046}\u{3081}\u{308B}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "6b7cd1b2cdfeeef8615077cadd6a0625f417f287652991c80206dbd82db17bf317d5c50a80bd9edd836b39daa1b6973359944c46d3fcc0129198dc7dc5cd0e68", "xprv9s21ZrQH143K2TuQM4HcbBBtvC19SaDgqn6cL16KTaPEazB26iCDfxABvBi9driWcbnF4rcLVpkx5iGG7zH2QcN7qNxL4cpb7mQ2G3ByAv7")
    jp.case("11", "\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{308F}\u{308C}\u{308B}\u{3000}\u{3089}\u{3044}\u{3046}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "a44ba7054ac2f9226929d56505a51e13acdaa8a9097923ca07ea465c4c7e294c038f3f4e7e4b373726ba0057191aced6e48ac8d183f3a11569c426f0de414623", "xprv9s21ZrQH143K3XTGpC53cWswvhg6GVQ1dE1yty6F9VhBcE7rnXmStuKwtaZNXRxw5N7tsh1REyAxun1S5BCYvhD5pNwxWUMMZaHwjTmXFdb")
    jp.case("12", "\u{305B}\u{307E}\u{3044}\u{3000}\u{3046}\u{3061}\u{304C}\u{308F}\u{3000}\u{3042}\u{305A}\u{304D}\u{3000}\u{304B}\u{308D}\u{3046}\u{3000}\u{3081}\u{305A}\u{3089}\u{3057}\u{3044}\u{3000}\u{3060}\u{3093}\u{3061}\u{3000}\u{307E}\u{3059}\u{304F}\u{3000}\u{304A}\u{3055}\u{3081}\u{308B}\u{3000}\u{3066}\u{3044}\u{307C}\u{3046}\u{3000}\u{3042}\u{305F}\u{308B}\u{3000}\u{3059}\u{3042}\u{306A}\u{3000}\u{3048}\u{3057}\u{3083}\u{304F}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "344cef9efc37d0cb36d89def03d09144dd51167923487eec42c487f7428908546fa31a3c26b7391a2b3afe7db81b9f8c5007336b58e269ea0bd10749a87e0193", "xprv9s21ZrQH143K2fhvZfecKw8znj6QkGGV2F2t17BWA6VnanejVWBjQeV5DspseWdSvN49rrFpocPGt7aSGk9R5wJfC1LAwFMt6hV9qS7yGKR")
    jp.case("13", "\u{306C}\u{3059}\u{3080}\u{3000}\u{3075}\u{3063}\u{304B}\u{3064}\u{3000}\u{3046}\u{3069}\u{3093}\u{3000}\u{3053}\u{3046}\u{308A}\u{3064}\u{3000}\u{3057}\u{3064}\u{3058}\u{3000}\u{308A}\u{3087}\u{3046}\u{308A}\u{3000}\u{304A}\u{305F}\u{304C}\u{3044}\u{3000}\u{305B}\u{3082}\u{305F}\u{308C}\u{3000}\u{3042}\u{3064}\u{3081}\u{308B}\u{3000}\u{3044}\u{3061}\u{308A}\u{3085}\u{3046}\u{3000}\u{306F}\u{3093}\u{3057}\u{3083}\u{3000}\u{3054}\u{307E}\u{3059}\u{308A}\u{3000}\u{305D}\u{3093}\u{3051}\u{3044}\u{3000}\u{305F}\u{3044}\u{3061}\u{3087}\u{3046}\u{3000}\u{3089}\u{3057}\u{3093}\u{3070}\u{3093}\u{3000}\u{3076}\u{3093}\u{305B}\u{304D}\u{3000}\u{3084}\u{3059}\u{307F}\u{3000}\u{307B}\u{3044}\u{304F}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "b14e7d35904cb8569af0d6a016cee7066335a21c1c67891b01b83033cadb3e8a034a726e3909139ecd8b2eb9e9b05245684558f329b38480e262c1d6bc20ecc4", "xprv9s21ZrQH143K25BDHG8fiLEPvKD9QCWqqs8V4yz2NeZXHbDgnAYW1EL5k8KWcn1kGKmsHrqbNvePJaYWEgkEMjJEepwTFfVzzyYRN7cyJgM")
    jp.case("14", "\u{304F}\u{306E}\u{3046}\u{3000}\u{3066}\u{306C}\u{3050}\u{3044}\u{3000}\u{305D}\u{3093}\u{304B}\u{3044}\u{3000}\u{3059}\u{308D}\u{3063}\u{3068}\u{3000}\u{3061}\u{304D}\u{3085}\u{3046}\u{3000}\u{307B}\u{3042}\u{3093}\u{3000}\u{3068}\u{3055}\u{304B}\u{3000}\u{306F}\u{304F}\u{3057}\u{3085}\u{3000}\u{3072}\u{3073}\u{304F}\u{3000}\u{307F}\u{3048}\u{308B}\u{3000}\u{305D}\u{3056}\u{3044}\u{3000}\u{3066}\u{3093}\u{3059}\u{3046}\u{3000}\u{305F}\u{3093}\u{3074}\u{3093}\u{3000}\u{304F}\u{3057}\u{3087}\u{3046}\u{3000}\u{3059}\u{3044}\u{3088}\u{3046}\u{3073}\u{3000}\u{307F}\u{3051}\u{3093}\u{3000}\u{304D}\u{3055}\u{3089}\u{304E}\u{3000}\u{3052}\u{3056}\u{3093}\u{3000}\u{3075}\u{304F}\u{3056}\u{3064}\u{3000}\u{3042}\u{3064}\u{304B}\u{3046}\u{3000}\u{306F}\u{3084}\u{3044}\u{3000}\u{304F}\u{308D}\u{3046}\u{3000}\u{304A}\u{3084}\u{3086}\u{3073}\u{3000}\u{3053}\u{3059}\u{3046}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "32e78dce2aff5db25aa7a4a32b493b5d10b4089923f3320c8b287a77e512455443298351beb3f7eb2390c4662a2e566eec5217e1a37467af43b46668d515e41b", "xprv9s21ZrQH143K2gbMb94GNwdogai6fA3vTrALH8eoNJKqPWn9KyeBMhUQLpsN5ePJkZdHsPmyDsECNLRaYiposqDDqsbk3ANk9hbsSgmVq7G")
    jp.case("15", "\u{3042}\u{307F}\u{3082}\u{306E}\u{3000}\u{3044}\u{304D}\u{304A}\u{3044}\u{3000}\u{3075}\u{3044}\u{3046}\u{3061}\u{3000}\u{306B}\u{3052}\u{308B}\u{3000}\u{3056}\u{3093}\u{3057}\u{3087}\u{3000}\u{3058}\u{304B}\u{3093}\u{3000}\u{3064}\u{3044}\u{304B}\u{3000}\u{306F}\u{305F}\u{3093}\u{3000}\u{307B}\u{3042}\u{3093}\u{3000}\u{3059}\u{3093}\u{307D}\u{3046}\u{3000}\u{3066}\u{3061}\u{304C}\u{3044}\u{3000}\u{308F}\u{304B}\u{3081}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "0acf902cd391e30f3f5cb0605d72a4c849342f62bd6a360298c7013d714d7e58ddf9c7fdf141d0949f17a2c9c37ced1d8cb2edabab97c4199b142c829850154b", "xprv9s21ZrQH143K2Ec1okKMST9mN52SKEybSCeacWpAvPHMS5zFfMDfgwpJVXa96sd2sybGuJWE34CtSVYn42FBWLmFgmGeEmRvDriPnZVjWnU")
    jp.case("16", "\u{3059}\u{308D}\u{3063}\u{3068}\u{3000}\u{306B}\u{304F}\u{3057}\u{307F}\u{3000}\u{306A}\u{3084}\u{3080}\u{3000}\u{305F}\u{3068}\u{3048}\u{308B}\u{3000}\u{3078}\u{3044}\u{3053}\u{3046}\u{3000}\u{3059}\u{304F}\u{3046}\u{3000}\u{304D}\u{306A}\u{3044}\u{3000}\u{3051}\u{3063}\u{3066}\u{3044}\u{3000}\u{3068}\u{304F}\u{3079}\u{3064}\u{3000}\u{306D}\u{3063}\u{3057}\u{3093}\u{3000}\u{3044}\u{305F}\u{307F}\u{3000}\u{305B}\u{3093}\u{305B}\u{3044}\u{3000}\u{304A}\u{304F}\u{308A}\u{304C}\u{306A}\u{3000}\u{307E}\u{304B}\u{3044}\u{3000}\u{3068}\u{304F}\u{3044}\u{3000}\u{3051}\u{3042}\u{306A}\u{3000}\u{3044}\u{304D}\u{304A}\u{3044}\u{3000}\u{305D}\u{305D}\u{3050}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "9869e220bec09b6f0c0011f46e1f9032b269f096344028f5006a6e69ea5b0b8afabbb6944a23e11ebd021f182dd056d96e4e3657df241ca40babda532d364f73", "xprv9s21ZrQH143K2KKucNRqjGFooHw87xXFQpZGNZ1W7Vwtkr2YMkXFuxnMvqc8cegm8jkrVswEWuNEsGtFkaEedAG2cRTTtsz1bM6o8fCu3Pg")
    jp.case("17", "\u{304B}\u{307B}\u{3054}\u{3000}\u{304D}\u{3046}\u{3044}\u{3000}\u{3086}\u{305F}\u{304B}\u{3000}\u{307F}\u{3059}\u{3048}\u{308B}\u{3000}\u{3082}\u{3089}\u{3046}\u{3000}\u{304C}\u{3063}\u{3053}\u{3046}\u{3000}\u{3088}\u{305D}\u{3046}\u{3000}\u{305A}\u{3063}\u{3068}\u{3000}\u{3068}\u{304D}\u{3069}\u{304D}\u{3000}\u{3057}\u{305F}\u{3046}\u{3051}\u{3000}\u{306B}\u{3093}\u{304B}\u{3000}\u{306F}\u{3063}\u{3053}\u{3046}\u{3000}\u{3064}\u{307F}\u{304D}\u{3000}\u{3059}\u{3046}\u{3058}\u{3064}\u{3000}\u{3088}\u{3051}\u{3044}\u{3000}\u{304F}\u{3052}\u{3093}\u{3000}\u{3082}\u{304F}\u{3066}\u{304D}\u{3000}\u{307E}\u{308F}\u{308A}\u{3000}\u{305B}\u{3081}\u{308B}\u{3000}\u{3052}\u{3056}\u{3044}\u{3000}\u{306B}\u{3052}\u{308B}\u{3000}\u{306B}\u{3093}\u{305F}\u{3044}\u{3000}\u{305F}\u{3093}\u{305D}\u{304F}\u{3000}\u{307B}\u{305D}\u{304F}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "713b7e70c9fbc18c831bfd1f03302422822c3727a93a5efb9659bec6ad8d6f2c1b5c8ed8b0b77775feaf606e9d1cc0a84ac416a85514ad59f5541ff5e0382481", "xprv9s21ZrQH143K2MXrVTP5hyWW9js9D8qipo9vVRTKYPCB8Mtw4XE57uepG7wuHRk3ZJLGAq1tdJ4So8hYHu4gBaJ4NANPjb1CJCpDd3e9H87")
    jp.case("18", "\u{3081}\u{3044}\u{3048}\u{3093}\u{3000}\u{3055}\u{306E}\u{3046}\u{3000}\u{3081}\u{3060}\u{3064}\u{3000}\u{3059}\u{3066}\u{308B}\u{3000}\u{304D}\u{306C}\u{3054}\u{3057}\u{3000}\u{308D}\u{3093}\u{3071}\u{3000}\u{306F}\u{3093}\u{3053}\u{3000}\u{307E}\u{3051}\u{308B}\u{3000}\u{305F}\u{3044}\u{304A}\u{3046}\u{3000}\u{3055}\u{304B}\u{3044}\u{3057}\u{3000}\u{306D}\u{3093}\u{3044}\u{308A}\u{3000}\u{306F}\u{3076}\u{3089}\u{3057}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "06e1d5289a97bcc95cb4a6360719131a786aba057d8efd603a547bd254261c2a97fcd3e8a4e766d5416437e956b388336d36c7ad2dba4ee6796f0249b10ee961", "xprv9s21ZrQH143K3ZVFWWSR9XVXY8EMqCNdj7YUx4DKdcCFitEsSH18aPcufobUfP3w9xz1XTUThwC4cYuf8VWvSwYWs8aTTAi7mr9jDsGHYLU")
    jp.case("19", "\u{305B}\u{3093}\u{3071}\u{3044}\u{3000}\u{304A}\u{3057}\u{3048}\u{308B}\u{3000}\u{3050}\u{3093}\u{304B}\u{3093}\u{3000}\u{3082}\u{3089}\u{3046}\u{3000}\u{304D}\u{3042}\u{3044}\u{3000}\u{304D}\u{307C}\u{3046}\u{3000}\u{3084}\u{304A}\u{3084}\u{3000}\u{3044}\u{305B}\u{3048}\u{3073}\u{3000}\u{306E}\u{3044}\u{305A}\u{3000}\u{3058}\u{3085}\u{3057}\u{3093}\u{3000}\u{3088}\u{3086}\u{3046}\u{3000}\u{304D}\u{307F}\u{3064}\u{3000}\u{3055}\u{3068}\u{3044}\u{3082}\u{3000}\u{3061}\u{3093}\u{3082}\u{304F}\u{3000}\u{3061}\u{308F}\u{308F}\u{3000}\u{3057}\u{3093}\u{305B}\u{3044}\u{3058}\u{3000}\u{3068}\u{3081}\u{308B}\u{3000}\u{306F}\u{3061}\u{307F}\u{3064}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "1fef28785d08cbf41d7a20a3a6891043395779ed74503a5652760ee8c24dfe60972105ee71d5168071a35ab7b5bd2f8831f75488078a90f0926c8e9171b2bc4a", "xprv9s21ZrQH143K3CXbNxjnq5iemN7AzZrtE71rvBAuZ4BnebovyS2hK3yjbAzsX6mrdxK8fa4kXPjnCC9FHpwgaPwZuCbrUJ4sj6xdPPYNeKK")
    jp.case("20", "\u{3053}\u{3053}\u{308D}\u{3000}\u{3044}\u{3069}\u{3046}\u{3000}\u{304D}\u{3042}\u{3064}\u{3000}\u{305D}\u{3046}\u{304C}\u{3093}\u{304D}\u{3087}\u{3046}\u{3000}\u{3078}\u{3044}\u{3042}\u{3093}\u{3000}\u{305B}\u{3064}\u{308A}\u{3064}\u{3000}\u{3054}\u{3046}\u{305B}\u{3044}\u{3000}\u{306F}\u{3044}\u{3061}\u{3000}\u{3044}\u{3073}\u{304D}\u{3000}\u{304D}\u{3053}\u{304F}\u{3000}\u{3042}\u{3093}\u{3044}\u{3000}\u{304A}\u{3061}\u{3064}\u{304F}\u{3000}\u{304D}\u{3053}\u{3048}\u{308B}\u{3000}\u{3051}\u{3093}\u{3068}\u{3046}\u{3000}\u{305F}\u{3044}\u{3053}\u{3000}\u{3059}\u{3059}\u{3081}\u{308B}\u{3000}\u{306F}\u{3063}\u{3051}\u{3093}\u{3000}\u{3066}\u{3044}\u{3069}\u{3000}\u{306F}\u{3093}\u{304A}\u{3093}\u{3000}\u{3044}\u{3093}\u{3055}\u{3064}\u{3000}\u{3046}\u{306A}\u{304E}\u{3000}\u{3057}\u{306D}\u{307E}\u{3000}\u{308C}\u{3044}\u{307C}\u{3046}\u{3000}\u{307F}\u{3064}\u{304B}\u{308B}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "43de99b502e152d4c198542624511db3007c8f8f126a30818e856b2d8a20400d29e7a7e3fdd21f909e23be5e3c8d9aee3a739b0b65041ff0b8637276703f65c2", "xprv9s21ZrQH143K2WyZ5cAUSqkC89FeL4mrEG9N9VEhh9pR2g6SQjWbXNufkfBwwaZtMfpDzip9fZjm3huvMEJASWviaGqG1A6bDmoSQzd3YFy")
    jp.case("21", "\u{3046}\u{308A}\u{304D}\u{308C}\u{3000}\u{3055}\u{3044}\u{305B}\u{3044}\u{3000}\u{3058}\u{3086}\u{3046}\u{3000}\u{3080}\u{308D}\u{3093}\u{3000}\u{3068}\u{3069}\u{3051}\u{308B}\u{3000}\u{3050}\u{3046}\u{305F}\u{3089}\u{3000}\u{306F}\u{3044}\u{308C}\u{3064}\u{3000}\u{3072}\u{3051}\u{3064}\u{3000}\u{3044}\u{305A}\u{308C}\u{3000}\u{3046}\u{3061}\u{3042}\u{308F}\u{305B}\u{3000}\u{304A}\u{3055}\u{3081}\u{308B}\u{3000}\u{304A}\u{305F}\u{304F}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "3d711f075ee44d8b535bb4561ad76d7d5350ea0b1f5d2eac054e869ff7963cdce9581097a477d697a2a9433a0c6884bea10a2193647677977c9820dd0921cbde", "xprv9s21ZrQH143K49xMPBpnqsaXt6EECMPzVAvr18EiiJMHfgEedw28JiSCpB5DLGQB19NU2iiG4g7vVnLC6jn75B4n3LHCPwhpU6o7Srd6jYt")
    jp.case("22", "\u{3046}\u{308A}\u{304D}\u{308C}\u{3000}\u{3046}\u{306D}\u{308B}\u{3000}\u{305B}\u{3063}\u{3055}\u{305F}\u{304F}\u{307E}\u{3000}\u{304D}\u{3082}\u{3061}\u{3000}\u{3081}\u{3093}\u{304D}\u{3087}\u{3000}\u{3078}\u{3044}\u{305F}\u{304F}\u{3000}\u{305F}\u{307E}\u{3054}\u{3000}\u{305C}\u{3063}\u{304F}\u{3000}\u{3073}\u{3058}\u{3085}\u{3064}\u{304B}\u{3093}\u{3000}\u{3055}\u{3093}\u{305D}\u{3000}\u{3080}\u{305B}\u{308B}\u{3000}\u{305B}\u{3044}\u{3058}\u{3000}\u{306D}\u{304F}\u{305F}\u{3044}\u{3000}\u{3057}\u{306F}\u{3089}\u{3044}\u{3000}\u{305B}\u{304A}\u{3046}\u{3000}\u{306D}\u{3093}\u{3069}\u{3000}\u{305F}\u{3093}\u{307E}\u{3064}\u{3000}\u{304C}\u{3044}\u{3051}\u{3093}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "753ec9e333e616e9471482b4b70a18d413241f1e335c65cd7996f32b66cf95546612c51dcf12ead6f805f9ee3d965846b894ae99b24204954be80810d292fcdd", "xprv9s21ZrQH143K2WyY1Me9W7T8Wg7yQa9WFVAEn1vhoDkkP43dBVhsagabzEKMaz7UNtczbKkNowDLXSyVipJXVEBcpYJGBJ6ZaVDXNGoLStz")
    jp.case("23", "\u{3046}\u{3061}\u{3085}\u{3046}\u{3000}\u{3075}\u{305D}\u{304F}\u{3000}\u{3072}\u{3057}\u{3087}\u{3000}\u{304C}\u{3061}\u{3087}\u{3046}\u{3000}\u{3046}\u{3051}\u{3082}\u{3064}\u{3000}\u{3081}\u{3044}\u{305D}\u{3046}\u{3000}\u{307F}\u{304B}\u{3093}\u{3000}\u{305D}\u{3056}\u{3044}\u{3000}\u{3044}\u{3070}\u{308B}\u{3000}\u{3046}\u{3051}\u{3068}\u{308B}\u{3000}\u{3055}\u{3093}\u{307E}\u{3000}\u{3055}\u{3053}\u{3064}\u{3000}\u{304A}\u{3046}\u{3055}\u{307E}\u{3000}\u{3071}\u{3093}\u{3064}\u{3000}\u{3057}\u{3072}\u{3087}\u{3046}\u{3000}\u{3081}\u{3057}\u{305F}\u{3000}\u{305F}\u{306F}\u{3064}\u{3000}\u{3044}\u{3061}\u{3076}\u{3000}\u{3064}\u{3046}\u{3058}\u{3087}\u{3046}\u{3000}\u{3066}\u{3055}\u{304E}\u{3087}\u{3046}\u{3000}\u{304D}\u{3064}\u{306D}\u{3000}\u{307F}\u{3059}\u{3048}\u{308B}\u{3000}\u{3044}\u{308A}\u{3050}\u{3061}\u{3000}\u{304B}\u{3081}\u{308C}\u{304A}\u{3093}", "\u{334D}\u{30AC}\u{30D0}\u{30F4}\u{30A1}\u{3071}\u{3070}\u{3050}\u{309E}\u{3061}\u{3062}\u{5341}\u{4EBA}\u{5341}\u{8272}", "346b7321d8c04f6f37b49fdf062a2fddc8e1bf8f1d33171b65074531ec546d1d3469974beccb1a09263440fc92e1042580a557fdce314e27ee4eabb25fa5e5fe", "xprv9s21ZrQH143K2qVq43Phs1xyVc6jSxXHWJ6CDJjod3cgyEin7hgeQV6Dkw6s1LSfMYxoah4bPAnW4wmXfDUS9ghBEM18xoY634CBtX8HPrA")
    ext.case("xpub661MyMwAqRbcFtXgS5sYJABqqG9YLmC4Q1Rdap9gSE8NqtwybGhePY2gZ29ESFjqJoCu1Rupje8YtGqsefD265TMg7usUDFdp6W1EGMcet8")
    ext.case("xprv9s21ZrQH143K3QTDL4LXw2F7HEK3wJUD2nW2nRk4stbPy6cq3jPPqjiChkVvvNKmPGJxWUtg6LnF5kejMRNNU3TGtRBeJgk33yuGBxrMPHi")
    ext.case("xpub68Gmy5EdvgibQVfPdqkBBCHxA5htiqg55crXYuXoQRKfDBFA1WEjWgP6LHhwBZeNK1VTsfTFUHCdrfp1bgwQ9xv5ski8PX9rL2dZXvgGDnw")
    ext.case("xprv9uHRZZhk6KAJC1avXpDAp4MDc3sQKNxDiPvvkX8Br5ngLNv1TxvUxt4cV1rGL5hj6KCesnDYUhd7oWgT11eZG7XnxHrnYeSvkzY7d2bhkJ7")
    ext.case("xpub6ASuArnXKPbfEwhqN6e3mwBcDTgzisQN1wXN9BJcM47sSikHjJf3UFHKkNAWbWMiGj7Wf5uMash7SyYq527Hqck2AxYysAA7xmALppuCkwQ")
    ext.case("xprv9wTYmMFdV23N2TdNG573QoEsfRrWKQgWeibmLntzniatZvR9BmLnvSxqu53Kw1UmYPxLgboyZQaXwTCg8MSY3H2EU4pWcQDnRnrVA1xe8fs")
    ext.case("xpub6D4BDPcP2GT577Vvch3R8wDkScZWzQzMMUm3PWbmWvVJrZwQY4VUNgqFJPMM3No2dFDFGTsxxpG5uJh7n7epu4trkrX7x7DogT5Uv6fcLW5")
    ext.case("xprv9z4pot5VBttmtdRTWfWQmoH1taj2axGVzFqSb8C9xaxKymcFzXBDptWmT7FwuEzG3ryjH4ktypQSAewRiNMjANTtpgP4mLTj34bhnZX7UiM")
    ext.case("xpub6FHa3pjLCk84BayeJxFW2SP4XRrFd1JYnxeLeU8EqN3vDfZmbqBqaGJAyiLjTAwm6ZLRQUMv1ZACTj37sR62cfN7fe5JnJ7dh8zL4fiyLHV")
    ext.case("xprvA2JDeKCSNNZky6uBCviVfJSKyQ1mDYahRjijr5idH2WwLsEd4Hsb2Tyh8RfQMuPh7f7RtyzTtdrbdqqsunu5Mm3wDvUAKRHSC34sJ7in334")
    ext.case("xpub6H1LXWLaKsWFhvm6RVpEL9P4KfRZSW7abD2ttkWP3SSQvnyA8FSVqNTEcYFgJS2UaFcxupHiYkro49S8yGasTvXEYBVPamhGW6cFJodrTHy")
    ext.case("xprvA41z7zogVVwxVSgdKUHDy1SKmdb533PjDz7J6N6mV6uS3ze1ai8FHa8kmHScGpWmj4WggLyQjgPie1rFSruoUihUZREPSL39UNdE3BBDu76")
    ext.case("xpub661MyMwAqRbcFW31YEwpkMuc5THy2PSt5bDMsktWQcFF8syAmRUapSCGu8ED9W6oDMSgv6Zz8idoc4a6mr8BDzTJY47LJhkJ8UB7WEGuduB")
    ext.case("xprv9s21ZrQH143K31xYSDQpPDxsXRTUcvj2iNHm5NUtrGiGG5e2DtALGdso3pGz6ssrdK4PFmM8NSpSBHNqPqm55Qn3LqFtT2emdEXVYsCzC2U")
    ext.case("xpub69H7F5d8KSRgmmdJg2KhpAK8SR3DjMwAdkxj3ZuxV27CprR9LgpeyGmXUbC6wb7ERfvrnKZjXoUmmDznezpbZb7ap6r1D3tgFxHmwMkQTPH")
    ext.case("xprv9vHkqa6EV4sPZHYqZznhT2NPtPCjKuDKGY38FBWLvgaDx45zo9WQRUT3dKYnjwih2yJD9mkrocEZXo1ex8G81dwSM1fwqWpWkeS3v86pgKt")
    ext.case("xpub6ASAVgeehLbnwdqV6UKMHVzgqAG8Gr6riv3Fxxpj8ksbH9ebxaEyBLZ85ySDhKiLDBrQSARLq1uNRts8RuJiHjaDMBU4Zn9h8LZNnBC5y4a")
    ext.case("xprv9wSp6B7kry3Vj9m1zSnLvN3xH8RdsPP1Mh7fAaR7aRLcQMKTR2vidYEeEg2mUCTAwCd6vnxVrcjfy2kRgVsFawNzmjuHc2YmYRmagcEPdU9")
    ext.case("xpub6DF8uhdarytz3FWdA8TvFSvvAh8dP3283MY7p2V4SeE2wyWmG5mg5EwVvmdMVCQcoNJxGoWaU9DCWh89LojfZ537wTfunKau47EL2dhHKon")
    ext.case("xprv9zFnWC6h2cLgpmSA46vutJzBcfJ8yaJGg8cX1e5StJh45BBciYTRXSd25UEPVuesF9yog62tGAQtHjXajPPdbRCHuWS6T8XA2ECKADdw4Ef")
    ext.case("xpub6ERApfZwUNrhLCkDtcHTcxd75RbzS1ed54G1LkBUHQVHQKqhMkhgbmJbZRkrgZw4koxb5JaHWkY4ALHY2grBGRjaDMzQLcgJvLJuZZvRcEL")
    ext.case("xprvA1RpRA33e1JQ7ifknakTFpgNXPmW2YvmhqLQYMmrj4xJXXWYpDPS3xz7iAxn8L39njGVyuoseXzU6rcxFLJ8HFsTjSyQbLYnMpCqE2VbFWc")
    ext.case("xpub6FnCn6nSzZAw5Tw7cgR9bi15UV96gLZhjDstkXXxvCLsUXBGXPdSnLFbdpq8p9HmGsApME5hQTZ3emM2rnY5agb9rXpVGyy3bdW6EEgAtqt")
    ext.case("xprvA2nrNbFZABcdryreWet9Ea4LvTJcGsqrMzxHx98MMrotbir7yrKCEXw7nadnHM8Dq38EGfSh6dqA9QWTyefMLEcBYJUuekgW4BYPJcr9E7j")
    ext.case("xpub661MyMwAqRbcEZVB4dScxMAdx6d4nFc9nvyvH3v4gJL378CSRZiYmhRoP7mBy6gSPSCYk6SzXPTf3ND1cZAceL7SfJ1Z3GC8vBgp2epUt13")
    ext.case("xprv9s21ZrQH143K25QhxbucbDDuQ4naNntJRi4KUfWT7xo4EKsHt2QJDu7KXp1A3u7Bi1j8ph3EGsZ9Xvz9dGuVrtHHs7pXeTzjuxBrCmmhgC6")
    ext.case("xpub68NZiKmJWnxxS6aaHmn81bvJeTESw724CRDs6HbuccFQN9Ku14VQrADWgqbhhTHBaohPX4CjNLf9fq9MYo6oDaPPLPxSb7gwQN3ih19Zm4Y")
    ext.case("xprv9uPDJpEQgRQfDcW7BkF7eTya6RPxXeJCqCJGHuCJ4GiRVLzkTXBAJMu2qaMWPrS7AANYqdq6vcBcBUdJCVVFceUvJFjaPdGZ2y9WACViL4L")
    ext.case("xpub661MyMwAqRbcGczjuMoRm6dXaLDEhW1u34gKenbeYqAix21mdUKJyuyu5F1rzYGVxyL6tmgBUAEPrEz92mBXjByMRiJdba9wpnN37RLLAXa")
    ext.case("xprv9s21ZrQH143K48vGoLGRPxgo2JNkJ3J3fqkirQC2zVdk5Dgd5w14S7fRDyHH4dWNHUgkvsvNDCkvAwcSHNAQwhwgNMgZhLtQC63zxwhQmRv")
    ext.case("xpub69AUMk3qDBi3uW1sXgjCmVjJ2G6WQoYSnNHyzkmdCHEhSZ4tBok37xfFEqHd2AddP56Tqp4o56AePAgCjYdvpW2PU2jbUPFKsav5ut6Ch1m")
    ext.case("xprv9vB7xEWwNp9kh1wQRfCCQMnZUEG21LpbR9NPCNN1dwhiZkjjeGRnaALmPXCX7SgjFTiCTT6bXes17boXtjq3xLpcDjzEuGLQBM5ohqkao9G")
    ext.case("xpub6BJA1jSqiukeaesWfxe6sNK9CCGaujFFSJLomWHprUL9DePQ4JDkM5d88n49sMGJxrhpjazuXYWdMf17C9T5XnxkopaeS7jGk1GyyVziaMt")
    ext.case("xprv9xJocDuwtYCMNAo3Zw76WENQeAS6WGXQ55RCy7tDJ8oALr4FWkuVoHJeHVAcAqiZLE7Je3vZJHxspZdFHfnBEjHqU5hG1Jaj32dVoS6XLT1")
    ext.bad("xpub661MyMwAqRbcEYS8w7XLSVeEsBXy79zSzH1J8vCdxAZningWLdN3zgtU6LBpB85b3D2yc8sfvZU521AAwdZafEz7mnzBBsz4wKY5fTtTQBm")
    ext.bad("xprv9s21ZrQH143K24Mfq5zL5MhWK9hUhhGbd45hLXo2Pq2oqzMMo63oStZzFGTQQD3dC4H2D5GBj7vWvSQaaBv5cxi9gafk7NF3pnBju6dwKvH")
    ext.bad("xpub661MyMwAqRbcEYS8w7XLSVeEsBXy79zSzH1J8vCdxAZningWLdN3zgtU6Txnt3siSujt9RCVYsx4qHZGc62TG4McvMGcAUjeuwZdduYEvFn")
    ext.bad("xprv9s21ZrQH143K24Mfq5zL5MhWK9hUhhGbd45hLXo2Pq2oqzMMo63oStZzFGpWnsj83BHtEy5Zt8CcDr1UiRXuWCmTQLxEK9vbz5gPstX92JQ")
    ext.bad("xpub661MyMwAqRbcEYS8w7XLSVeEsBXy79zSzH1J8vCdxAZningWLdN3zgtU6N8ZMMXctdiCjxTNq964yKkwrkBJJwpzZS4HS2fxvyYUA4q2Xe4")
    ext.bad("xprv9s21ZrQH143K24Mfq5zL5MhWK9hUhhGbd45hLXo2Pq2oqzMMo63oStZzFAzHGBP2UuGCqWLTAPLcMtD9y5gkZ6Eq3Rjuahrv17fEQ3Qen6J")
    ext.bad("xprv9s2SPatNQ9Vc6GTbVMFPFo7jsaZySyzk7L8n2uqKXJen3KUmvQNTuLh3fhZMBoG3G4ZW1N2kZuHEPY53qmbZzCHshoQnNf4GvELZfqTUrcv")
    ext.bad("xpub661no6RGEX3uJkY4bNnPcw4URcQTrSibUZ4NqJEw5eBkv7ovTwgiT91XX27VbEXGENhYRCf7hyEbWrR3FewATdCEebj6znwMfQkhRYHRLpJ")
    ext.bad("xprv9s21ZrQH4r4TsiLvyLXqM9P7k1K3EYhA1kkD6xuquB5i39AU8KF42acDyL3qsDbU9NmZn6MsGSUYZEsuoePmjzsB3eFKSUEh3Gu1N3cqVUN")
    ext.bad("xpub661MyMwAuDcm6CRQ5N4qiHKrJ39Xe1R1NyfouMKTTWcguwVcfrZJaNvhpebzGerh7gucBvzEQWRugZDuDXjNDRmXzSZe4c7mnTK97pTvGS8")
    ext.bad("DMwo58pR1QLEFihHiXPVykYB6fJmsTeHvyTp7hRThAtCX8CvYzgPcn8XnmdfHGMQzT7ayAmfo4z3gY5KfbrZWZ6St24UVf2Qgo6oujFktLHdHY4")
    ext.bad("DMwo58pR1QLEFihHiXPVykYB6fJmsTeHvyTp7hRThAtCX8CvYzgPcn8XnmdfHPmHJiEDXkTiJTVV9rHEBUem2mwVbbNfvT2MTcAqj3nesx8uBf9")
    ext.bad("xprv9s21ZrQH143K3QTDL4LXw2F7HEK3wJUD2nW2nRk4stbPy6cq3jPPqjiChkVvvNKmPGJxWUtg6LnF5kejMRNNU3TGtRBeJgk33yuGBxrMPHL")
    same("bip32 path m", "m", bpath.show(Bip32.path.read("m")))
    same("bip32 path m/0", "m/0", bpath.show(Bip32.path.read("m/0")))
    same("bip32 path m/0'", "m/0'", bpath.show(Bip32.path.read("m/0'")))
    same("bip32 path m/0'/1", "m/0'/1", bpath.show(Bip32.path.read("m/0'/1")))
    same("bip32 path m/0'/1'", "m/0'/1'", bpath.show(Bip32.path.read("m/0'/1'")))
    same("bip32 path m/0'/1/2'", "m/0'/1/2'", bpath.show(Bip32.path.read("m/0'/1/2'")))
    same("bip32 path m/0'/1/2'/2", "m/0'/1/2'/2", bpath.show(Bip32.path.read("m/0'/1/2'/2")))
    same("bip32 path m/0'/1/2'/2/1000000000", "m/0'/1/2'/2/1000000000", bpath.show(Bip32.path.read("m/0'/1/2'/2/1000000000")))
    same("bip32 path m/0/2147483647'", "m/0/2147483647'", bpath.show(Bip32.path.read("m/0/2147483647'")))
    same("bip32 path m/0/2147483647'/1", "m/0/2147483647'/1", bpath.show(Bip32.path.read("m/0/2147483647'/1")))
    same("bip32 path m/0/2147483647'/1/2147483646'", "m/0/2147483647'/1/2147483646'", bpath.show(Bip32.path.read("m/0/2147483647'/1/2147483646'")))
    same("bip32 path m/0/2147483647'/1/2147483646'/2", "m/0/2147483647'/1/2147483646'/2", bpath.show(Bip32.path.read("m/0/2147483647'/1/2147483646'/2")))
    same("bip32 path rejects m/2147483648", "none", bpath.show(Bip32.path.read("m/2147483648")))
    same("bip32 path rejects m//1", "none", bpath.show(Bip32.path.read("m//1")))
    same("bip32 path rejects m/1/", "none", bpath.show(Bip32.path.read("m/1/")))
    same("bip32 path rejects x/1", "none", bpath.show(Bip32.path.read("x/1")))
    same("bip32 path rejects m/1h", "none", bpath.show(Bip32.path.read("m/1h")))
    same("bip32 path rejects m/'", "none", bpath.show(Bip32.path.read("m/'")))
    master.case("000102030405060708090a0b0c0d0e0f", "xprv9s21ZrQH143K3QTDL4LXw2F7HEK3wJUD2nW2nRk4stbPy6cq3jPPqjiChkVvvNKmPGJxWUtg6LnF5kejMRNNU3TGtRBeJgk33yuGBxrMPHi")
    master.case("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e7b7875726f6c696663605d5a5754514e4b484542", "xprv9s21ZrQH143K31xYSDQpPDxsXRTUcvj2iNHm5NUtrGiGG5e2DtALGdso3pGz6ssrdK4PFmM8NSpSBHNqPqm55Qn3LqFtT2emdEXVYsCzC2U")
    master.case("4b381541583be4423346c643850da4b320e46a87ae3d2a4e6da11eba819cd4acba45d239319ac14f863b8d5ab5a0d0c64d2e8a1e7d1457df2e5a3c51c73235be", "xprv9s21ZrQH143K25QhxbucbDDuQ4naNntJRi4KUfWT7xo4EKsHt2QJDu7KXp1A3u7Bi1j8ph3EGsZ9Xvz9dGuVrtHHs7pXeTzjuxBrCmmhgC6")
    master.case("3ddd5602285899a946114506157c7997e5444528f3003f6134712147db19b678", "xprv9s21ZrQH143K48vGoLGRPxgo2JNkJ3J3fqkirQC2zVdk5Dgd5w14S7fRDyHH4dWNHUgkvsvNDCkvAwcSHNAQwhwgNMgZhLtQC63zxwhQmRv")
    derive.case("000102030405060708090a0b0c0d0e0f", "m", "xprv9s21ZrQH143K3QTDL4LXw2F7HEK3wJUD2nW2nRk4stbPy6cq3jPPqjiChkVvvNKmPGJxWUtg6LnF5kejMRNNU3TGtRBeJgk33yuGBxrMPHi", "xpub661MyMwAqRbcFtXgS5sYJABqqG9YLmC4Q1Rdap9gSE8NqtwybGhePY2gZ29ESFjqJoCu1Rupje8YtGqsefD265TMg7usUDFdp6W1EGMcet8")
    derive.case("000102030405060708090a0b0c0d0e0f", "m/0'", "xprv9uHRZZhk6KAJC1avXpDAp4MDc3sQKNxDiPvvkX8Br5ngLNv1TxvUxt4cV1rGL5hj6KCesnDYUhd7oWgT11eZG7XnxHrnYeSvkzY7d2bhkJ7", "xpub68Gmy5EdvgibQVfPdqkBBCHxA5htiqg55crXYuXoQRKfDBFA1WEjWgP6LHhwBZeNK1VTsfTFUHCdrfp1bgwQ9xv5ski8PX9rL2dZXvgGDnw")
    derive.case("000102030405060708090a0b0c0d0e0f", "m/0'/1", "xprv9wTYmMFdV23N2TdNG573QoEsfRrWKQgWeibmLntzniatZvR9BmLnvSxqu53Kw1UmYPxLgboyZQaXwTCg8MSY3H2EU4pWcQDnRnrVA1xe8fs", "xpub6ASuArnXKPbfEwhqN6e3mwBcDTgzisQN1wXN9BJcM47sSikHjJf3UFHKkNAWbWMiGj7Wf5uMash7SyYq527Hqck2AxYysAA7xmALppuCkwQ")
    derive.case("000102030405060708090a0b0c0d0e0f", "m/0'/1/2'", "xprv9z4pot5VBttmtdRTWfWQmoH1taj2axGVzFqSb8C9xaxKymcFzXBDptWmT7FwuEzG3ryjH4ktypQSAewRiNMjANTtpgP4mLTj34bhnZX7UiM", "xpub6D4BDPcP2GT577Vvch3R8wDkScZWzQzMMUm3PWbmWvVJrZwQY4VUNgqFJPMM3No2dFDFGTsxxpG5uJh7n7epu4trkrX7x7DogT5Uv6fcLW5")
    derive.case("000102030405060708090a0b0c0d0e0f", "m/0'/1/2'/2", "xprvA2JDeKCSNNZky6uBCviVfJSKyQ1mDYahRjijr5idH2WwLsEd4Hsb2Tyh8RfQMuPh7f7RtyzTtdrbdqqsunu5Mm3wDvUAKRHSC34sJ7in334", "xpub6FHa3pjLCk84BayeJxFW2SP4XRrFd1JYnxeLeU8EqN3vDfZmbqBqaGJAyiLjTAwm6ZLRQUMv1ZACTj37sR62cfN7fe5JnJ7dh8zL4fiyLHV")
    derive.case("000102030405060708090a0b0c0d0e0f", "m/0'/1/2'/2/1000000000", "xprvA41z7zogVVwxVSgdKUHDy1SKmdb533PjDz7J6N6mV6uS3ze1ai8FHa8kmHScGpWmj4WggLyQjgPie1rFSruoUihUZREPSL39UNdE3BBDu76", "xpub6H1LXWLaKsWFhvm6RVpEL9P4KfRZSW7abD2ttkWP3SSQvnyA8FSVqNTEcYFgJS2UaFcxupHiYkro49S8yGasTvXEYBVPamhGW6cFJodrTHy")
    derive.case("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e7b7875726f6c696663605d5a5754514e4b484542", "m", "xprv9s21ZrQH143K31xYSDQpPDxsXRTUcvj2iNHm5NUtrGiGG5e2DtALGdso3pGz6ssrdK4PFmM8NSpSBHNqPqm55Qn3LqFtT2emdEXVYsCzC2U", "xpub661MyMwAqRbcFW31YEwpkMuc5THy2PSt5bDMsktWQcFF8syAmRUapSCGu8ED9W6oDMSgv6Zz8idoc4a6mr8BDzTJY47LJhkJ8UB7WEGuduB")
    derive.case("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e7b7875726f6c696663605d5a5754514e4b484542", "m/0", "xprv9vHkqa6EV4sPZHYqZznhT2NPtPCjKuDKGY38FBWLvgaDx45zo9WQRUT3dKYnjwih2yJD9mkrocEZXo1ex8G81dwSM1fwqWpWkeS3v86pgKt", "xpub69H7F5d8KSRgmmdJg2KhpAK8SR3DjMwAdkxj3ZuxV27CprR9LgpeyGmXUbC6wb7ERfvrnKZjXoUmmDznezpbZb7ap6r1D3tgFxHmwMkQTPH")
    derive.case("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e7b7875726f6c696663605d5a5754514e4b484542", "m/0/2147483647'", "xprv9wSp6B7kry3Vj9m1zSnLvN3xH8RdsPP1Mh7fAaR7aRLcQMKTR2vidYEeEg2mUCTAwCd6vnxVrcjfy2kRgVsFawNzmjuHc2YmYRmagcEPdU9", "xpub6ASAVgeehLbnwdqV6UKMHVzgqAG8Gr6riv3Fxxpj8ksbH9ebxaEyBLZ85ySDhKiLDBrQSARLq1uNRts8RuJiHjaDMBU4Zn9h8LZNnBC5y4a")
    derive.case("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e7b7875726f6c696663605d5a5754514e4b484542", "m/0/2147483647'/1", "xprv9zFnWC6h2cLgpmSA46vutJzBcfJ8yaJGg8cX1e5StJh45BBciYTRXSd25UEPVuesF9yog62tGAQtHjXajPPdbRCHuWS6T8XA2ECKADdw4Ef", "xpub6DF8uhdarytz3FWdA8TvFSvvAh8dP3283MY7p2V4SeE2wyWmG5mg5EwVvmdMVCQcoNJxGoWaU9DCWh89LojfZ537wTfunKau47EL2dhHKon")
    derive.case("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e7b7875726f6c696663605d5a5754514e4b484542", "m/0/2147483647'/1/2147483646'", "xprvA1RpRA33e1JQ7ifknakTFpgNXPmW2YvmhqLQYMmrj4xJXXWYpDPS3xz7iAxn8L39njGVyuoseXzU6rcxFLJ8HFsTjSyQbLYnMpCqE2VbFWc", "xpub6ERApfZwUNrhLCkDtcHTcxd75RbzS1ed54G1LkBUHQVHQKqhMkhgbmJbZRkrgZw4koxb5JaHWkY4ALHY2grBGRjaDMzQLcgJvLJuZZvRcEL")
    derive.case("fffcf9f6f3f0edeae7e4e1dedbd8d5d2cfccc9c6c3c0bdbab7b4b1aeaba8a5a29f9c999693908d8a8784817e7b7875726f6c696663605d5a5754514e4b484542", "m/0/2147483647'/1/2147483646'/2", "xprvA2nrNbFZABcdryreWet9Ea4LvTJcGsqrMzxHx98MMrotbir7yrKCEXw7nadnHM8Dq38EGfSh6dqA9QWTyefMLEcBYJUuekgW4BYPJcr9E7j", "xpub6FnCn6nSzZAw5Tw7cgR9bi15UV96gLZhjDstkXXxvCLsUXBGXPdSnLFbdpq8p9HmGsApME5hQTZ3emM2rnY5agb9rXpVGyy3bdW6EEgAtqt")
    derive.case("4b381541583be4423346c643850da4b320e46a87ae3d2a4e6da11eba819cd4acba45d239319ac14f863b8d5ab5a0d0c64d2e8a1e7d1457df2e5a3c51c73235be", "m", "xprv9s21ZrQH143K25QhxbucbDDuQ4naNntJRi4KUfWT7xo4EKsHt2QJDu7KXp1A3u7Bi1j8ph3EGsZ9Xvz9dGuVrtHHs7pXeTzjuxBrCmmhgC6", "xpub661MyMwAqRbcEZVB4dScxMAdx6d4nFc9nvyvH3v4gJL378CSRZiYmhRoP7mBy6gSPSCYk6SzXPTf3ND1cZAceL7SfJ1Z3GC8vBgp2epUt13")
    derive.case("4b381541583be4423346c643850da4b320e46a87ae3d2a4e6da11eba819cd4acba45d239319ac14f863b8d5ab5a0d0c64d2e8a1e7d1457df2e5a3c51c73235be", "m/0'", "xprv9uPDJpEQgRQfDcW7BkF7eTya6RPxXeJCqCJGHuCJ4GiRVLzkTXBAJMu2qaMWPrS7AANYqdq6vcBcBUdJCVVFceUvJFjaPdGZ2y9WACViL4L", "xpub68NZiKmJWnxxS6aaHmn81bvJeTESw724CRDs6HbuccFQN9Ku14VQrADWgqbhhTHBaohPX4CjNLf9fq9MYo6oDaPPLPxSb7gwQN3ih19Zm4Y")
    derive.case("3ddd5602285899a946114506157c7997e5444528f3003f6134712147db19b678", "m", "xprv9s21ZrQH143K48vGoLGRPxgo2JNkJ3J3fqkirQC2zVdk5Dgd5w14S7fRDyHH4dWNHUgkvsvNDCkvAwcSHNAQwhwgNMgZhLtQC63zxwhQmRv", "xpub661MyMwAqRbcGczjuMoRm6dXaLDEhW1u34gKenbeYqAix21mdUKJyuyu5F1rzYGVxyL6tmgBUAEPrEz92mBXjByMRiJdba9wpnN37RLLAXa")
    derive.case("3ddd5602285899a946114506157c7997e5444528f3003f6134712147db19b678", "m/0'", "xprv9vB7xEWwNp9kh1wQRfCCQMnZUEG21LpbR9NPCNN1dwhiZkjjeGRnaALmPXCX7SgjFTiCTT6bXes17boXtjq3xLpcDjzEuGLQBM5ohqkao9G", "xpub69AUMk3qDBi3uW1sXgjCmVjJ2G6WQoYSnNHyzkmdCHEhSZ4tBok37xfFEqHd2AddP56Tqp4o56AePAgCjYdvpW2PU2jbUPFKsav5ut6Ch1m")
    derive.case("3ddd5602285899a946114506157c7997e5444528f3003f6134712147db19b678", "m/0'/1'", "xprv9xJocDuwtYCMNAo3Zw76WENQeAS6WGXQ55RCy7tDJ8oALr4FWkuVoHJeHVAcAqiZLE7Je3vZJHxspZdFHfnBEjHqU5hG1Jaj32dVoS6XLT1", "xpub6BJA1jSqiukeaesWfxe6sNK9CCGaujFFSJLomWHprUL9DePQ4JDkM5d88n49sMGJxrhpjazuXYWdMf17C9T5XnxkopaeS7jGk1GyyVziaMt")
    pubckd.case("xpub68Gmy5EdvgibQVfPdqkBBCHxA5htiqg55crXYuXoQRKfDBFA1WEjWgP6LHhwBZeNK1VTsfTFUHCdrfp1bgwQ9xv5ski8PX9rL2dZXvgGDnw", 1n, "xpub6ASuArnXKPbfEwhqN6e3mwBcDTgzisQN1wXN9BJcM47sSikHjJf3UFHKkNAWbWMiGj7Wf5uMash7SyYq527Hqck2AxYysAA7xmALppuCkwQ")
    pubckd.case("xpub6D4BDPcP2GT577Vvch3R8wDkScZWzQzMMUm3PWbmWvVJrZwQY4VUNgqFJPMM3No2dFDFGTsxxpG5uJh7n7epu4trkrX7x7DogT5Uv6fcLW5", 2n, "xpub6FHa3pjLCk84BayeJxFW2SP4XRrFd1JYnxeLeU8EqN3vDfZmbqBqaGJAyiLjTAwm6ZLRQUMv1ZACTj37sR62cfN7fe5JnJ7dh8zL4fiyLHV")
    pubckd.case("xpub6FHa3pjLCk84BayeJxFW2SP4XRrFd1JYnxeLeU8EqN3vDfZmbqBqaGJAyiLjTAwm6ZLRQUMv1ZACTj37sR62cfN7fe5JnJ7dh8zL4fiyLHV", 1000000000n, "xpub6H1LXWLaKsWFhvm6RVpEL9P4KfRZSW7abD2ttkWP3SSQvnyA8FSVqNTEcYFgJS2UaFcxupHiYkro49S8yGasTvXEYBVPamhGW6cFJodrTHy")
    pubckd.case("xpub661MyMwAqRbcFW31YEwpkMuc5THy2PSt5bDMsktWQcFF8syAmRUapSCGu8ED9W6oDMSgv6Zz8idoc4a6mr8BDzTJY47LJhkJ8UB7WEGuduB", 0n, "xpub69H7F5d8KSRgmmdJg2KhpAK8SR3DjMwAdkxj3ZuxV27CprR9LgpeyGmXUbC6wb7ERfvrnKZjXoUmmDznezpbZb7ap6r1D3tgFxHmwMkQTPH")
    pubckd.case("xpub6ASAVgeehLbnwdqV6UKMHVzgqAG8Gr6riv3Fxxpj8ksbH9ebxaEyBLZ85ySDhKiLDBrQSARLq1uNRts8RuJiHjaDMBU4Zn9h8LZNnBC5y4a", 1n, "xpub6DF8uhdarytz3FWdA8TvFSvvAh8dP3283MY7p2V4SeE2wyWmG5mg5EwVvmdMVCQcoNJxGoWaU9DCWh89LojfZ537wTfunKau47EL2dhHKon")
    pubckd.case("xpub6ERApfZwUNrhLCkDtcHTcxd75RbzS1ed54G1LkBUHQVHQKqhMkhgbmJbZRkrgZw4koxb5JaHWkY4ALHY2grBGRjaDMzQLcgJvLJuZZvRcEL", 2n, "xpub6FnCn6nSzZAw5Tw7cgR9bi15UV96gLZhjDstkXXxvCLsUXBGXPdSnLFbdpq8p9HmGsApME5hQTZ3emM2rnY5agb9rXpVGyy3bdW6EEgAtqt")
    ext.bad("xprv9s21ZrQH143K24Mfq5zL5MhWK9hUhhGbd45hLXo2Pq2oqzMMo63oStZzF93Y5wvzdUayhgkkFoicQZcP3y52uPPxFnfoLZB21Teqt1VvEHx")
    ext.bad("xprv9s21ZrQH143K24Mfq5zL5MhWK9hUhhGbd45hLXo2Pq2oqzMMo63oStZzFAzHGBP2UuGCqWLTAPLcMtD5SDKr24z3aiUvKr9bJpdrcLg1y3G")
    ext.bad("xpub661MyMwAqRbcEYS8w7XLSVeEsBXy79zSzH1J8vCdxAZningWLdN3zgtU6Q5JXayek4PRsn35jii4veMimro1xefsM58PgBMrvdYre8QyULY")
    tap.case("d6889cb081036e0faefa3a35157ad71086b123b2b144b649798b494c300a961d", "", "b86e7be8f39bab32a6f2c0443abbc210f0edac0e2c53d501b36b64437d9c6c70", "53a1f6e454df1aa2776a2814a721372d6258050de330b3c6d10ee8f4e0dda343", "bc1p2wsldez5mud2yam29q22wgfh9439spgduvct83k3pm50fcxa5dps59h4z5")
    tap.case("187791b6f712a8ea41c8ecdd0ee77fab3e85263b37e1ec18a3651926b3a6cf27", "5b75adecf53548f3ec6ad7d78383bf84cc57b55a3127c72b9a2481752dd88b21", "cbd8679ba636c1110ea247542cfbd964131a6be84f873f7f3b62a777528ed001", "147c9c57132f6e7ecddba9800bb0c4449251c92a1e60371ee77557b6620f3ea3", "bc1pz37fc4cn9ah8anwm4xqqhvxygjf9rjf2resrw8h8w4tmvcs0863sa2e586")
    tap.case("93478e9488f956df2396be2ce6c5cced75f900dfa18e7dabd2428aae78451820", "c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b", "6af9e28dbf9d6aaf027696e2598a5b3d056f5fd2355a7fd5a37a0e5008132d30", "e4d810fd50586274face62b8a807eb9719cef49c04177cc6b76a9a4251d5450e", "bc1punvppl2stp38f7kwv2u2spltjuvuaayuqsthe34hd2dyy5w4g58qqfuag5")
    tap.case("ee4fe085983462a184015d1f782d6a5f8b9c2b60130aff050ce221ecf3786592", "6c2dc106ab816b73f9d07e3cd1ef2c8c1256f519748e0813e4edd2405d277bef", "9e0517edc8259bb3359255400b23ca9507f2a91cd1e4250ba068b4eafceba4a9", "712447206d7a5238acc7ff53fbe94a3b64539ad291c7cdbc490b7577e4b17df5", "bc1pwyjywgrd0ffr3tx8laflh6228dj98xkjj8rum0zfpd6h0e930h6saqxrrm")
    tap.case("f9f400803e683727b14f463836e1e78e1c64417638aa066919291a225f0e8dd8", "ab179431c28d3b68fb798957faf5497d69c883c6fb1e1cd9f81483d87bac90cc", "639f0281b7ac49e742cd25b7f188657626da1ad169209078e2761cefd91fd65e", "77e30a5522dd9f894c3f8b8bd4c4b2cf82ca7da8a3ea6a239655c39c050ab220", "bc1pwl3s54fzmk0cjnpl3w9af39je7pv5ldg504x5guk2hpecpg2kgsqaqstjq")
    tap.case("e0dfe2300b0dd746a3f8674dfd4525623639042569d829c7f0eed9602d263e6f", "ccbd66c6f7e8fdab47b3a486f59d28262be857f30d4773f2d5ea47f7761ce0e2", "b57bfa183d28eeb6ad688ddaabb265b4a41fbf68e5fed2c72c74de70d5a786f4", "91b64d5324723a985170e4dc5a0f84c041804f2cd12660fa5dec09fc21783605", "bc1pjxmy65eywgafs5tsunw95ruycpqcqnev6ynxp7jaasylcgtcxczs6n332e")
    tap.case("55adf4e8967fbd2e29f20ac896e60c3b0f1d5b0efa9d34941b5958c7b0a0312d", "2f6b2c5397b6d68ca18e09a3f05161668ffe93a988582d55c6f07bd5b3329def", "6579138e7976dc13b6a92f7bfd5a2fc7684f5ea42419d43368301470f3b74ed9", "75169f4001aa68f15bbed28b218df1d0a62cbbcf1188c6665110c293c907b831", "bc1pw5tf7sqp4f50zka7629jrr036znzew70zxyvvej3zrpf8jg8hqcssyuewe")
    tapsign.case(0n, "6b973d88838f27366ed61c9ad6367663045cb456e28335c109e30717ae0c6baa", "", 3n, "2405b971772ad26915c8dcdf10f238753a9b837e5f8e6a86fd7c0cce5b7296d9", "ed7c1647cb97379e76892be0cacff57ec4a7102aa24296ca39af7541246d8ff14d38958d4cc1e2e478e4d4a764bbfd835b16d4e314b72937b29833060b87276c03")
    tapsign.case(1n, "1e4da49f6aaf4e5cd175fe08a32bb5cb4863d963921255f33d3bc31e1343907f", "5b75adecf53548f3ec6ad7d78383bf84cc57b55a3127c72b9a2481752dd88b21", 131n, "ea260c3b10e60f6de018455cd0278f2f5b7e454be1999572789e6a9565d26080", "052aedffc554b41f52b521071793a6b88d6dbca9dba94cf34c83696de0c1ec35ca9c5ed4ab28059bd606a4f3a657eec0bb96661d42921b5f50a95ad33675b54f83")
    tapsign.case(3n, "d3c7af07da2d54f7a7735d3d0fc4f0a73164db638b2f2f7c43f711f6d4aa7e64", "c525714a7f49c28aedbbba78c005931a81c234b2f6c99a73e4d06082adc8bf2b", 1n, "97323385e57015b75b0339a549c56a948eb961555973f0951f555ae6039ef00d", "ff45f742a876139946a149ab4d9185574b98dc919d2eb6754f8abaa59d18b025637a3aa043b91817739554f4ed2026cf8022dbd83e351ce1fabc272841d2510a01")
    tapsign.case(4n, "f36bb07a11e469ce941d16b63b11b9b9120a84d9d87cff2c84a8d4affb438f4e", "ccbd66c6f7e8fdab47b3a486f59d28262be857f30d4773f2d5ea47f7761ce0e2", 0n, "a8e7aa924f0d58854185a490e6c41f6efb7b675c0f3331b7f14b549400b4d501", "b4010dd48a617db09926f729e79c33ae0b4e94b79f04a1ae93ede6315eb3669de185a17d2b0ac9ee09fd4c64b678a0b61a0a86fa888a273c8511be83bfd6810f")
    tapsign.case(6n, "415cfe9c15d9cea27d8104d5517c06e9de48e2f986b695e4f5ffebf230e725d8", "2f6b2c5397b6d68ca18e09a3f05161668ffe93a988582d55c6f07bd5b3329def", 2n, "241c14f2639d0d7139282aa6abde28dd8a067baa9d633e4e7230287ec2d02901", "a3785919a2ce3c4ce26f298c3d51619bc474ae24014bcdd31328cd8cfbab2eff3395fa0a16fe5f486d12f22a9cedded5ae74feb4bbe5351346508c5405bcfee002")
    tapsign.case(7n, "c7b0e81f0a9a0b0499e112279d718cca98e79a12e2f137c72ae5b213aad0d103", "6c2dc106ab816b73f9d07e3cd1ef2c8c1256f519748e0813e4edd2405d277bef", 130n, "65b6000cd2bfa6b7cf736767a8955760e62b6649058cbc970b7c0871d786346b", "ea0c6ba90763c2d3a296ad82ba45881abb4f426b3f87af162dd24d5109edc1cdd11915095ba47c3a9963dc1e6c432939872bc49212fe34c632cd3ab9fed429c482")
    tapsign.case(8n, "77863416be0d0665e517e1c375fd6f75839544eca553675ef7fdf4949518ebaa", "ab179431c28d3b68fb798957faf5497d69c883c6fb1e1cd9f81483d87bac90cc", 129n, "ec18ce6af99f43815db543f47b8af5ff5df3b2cb7315c955aa4a86e8143d2bf5", "bbc9584a11074e83bc8c6759ec55401f0ae7b03ef290c3139814f545b58a9f8127258000874f44bc46db7646322107d4d86aec8e73b8719a61fff761d75b5dd981")
    bip84.case("m/84'/0'/0'/0/0", "0330d54fd0dd420a6e5f8d3624f5f3482cae350f79d5f0753bf5beef9c2d91af3c", "bc1qcr8te4kr609gcawutmrza0j4xv80jy8z306fyu")
    bip84.case("m/84'/0'/0'/0/1", "03e775fd51f0dfb8cd865d9ff1cca2a158cf651fe997fdc9fee9c1d3b5e995ea77", "bc1qnjg0jd8228aq7egyzacy8cys3knf9xvrerkf9g")
    bip84.case("m/84'/0'/0'/1/0", "03025324888e429ab8e3dbaf1f7802648b9cd01e9b418485c5fa4c1b9b5700e1a6", "bc1q8c6fshw2dlwun7ekn9qwf37cu2rn755upcp6el")
    bip86.case("m/86'/0'/0'/0/0", "cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115", "a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c", "bc1p5cyxnuxmeuwuvkwfem96lqzszd02n6xdcjrs20cac6yqjjwudpxqkedrcr")
    bip86.case("m/86'/0'/0'/0/1", "83dfe85a3151d2517290da461fe2815591ef69f2b18a2ce63f01697a8b313145", "a82f29944d65b86ae6b5e5cc75e294ead6c59391a1edc5e016e3498c67fc7bbb", "bc1p4qhjn9zdvkux4e44uhx8tc55attvtyu358kutcqkudyccelu0was9fqzwh")
    bip86.case("m/86'/0'/0'/1/0", "399f1b2f4393f29a18c937859c5dd8a77350103157eb880f02e8c08214277cef", "882d74e5d0572d5a816cef0041a96b6c1de832f6f9676d9605c44d5e9a97d3dc", "bc1p3qkhfews2uk44qtvauqyr2ttdsw7svhkl9nkm9s9c3x4ax5h60wqwruhk7")
    p2wpkh.sign("70736274ff0100a00100000002fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f0000000000eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac11000000000107494830450221008b9d1dc26ba6a9cb62127b02742fa9d754cd3bebf337f7a55d114c8e5cdd30be022040529b194ba3f9281a99f2b1c0a19c0489bc22ede944ccf4ecbab4cc618ef3ed010001011f0046c323000000001600141d0f172a0ecb48aee1be1f2687d2963ae33f71a1000000", "619c335025c7f4012e556c2a58b2506e30b8511b53ade95ea316fd8c3286feb9", "025476c2e83188368da1ff3e292e7acafcdb3566bb0ad253f62fc70f07aeeb6357", "76a9141d0f172a0ecb48aee1be1f2687d2963ae33f71a188ac", T.Sats{0n, 600000000n}, "01000000000102fff7f7881a8099afa6940d42d1e7f6362bec38171ea3edf433541db4e4ad969f00000000494830450221008b9d1dc26ba6a9cb62127b02742fa9d754cd3bebf337f7a55d114c8e5cdd30be022040529b194ba3f9281a99f2b1c0a19c0489bc22ede944ccf4ecbab4cc618ef3ed01eeffffffef51e1b804cc89d182d279655c3aa89e815b1b309fe287d9b2b55d57b90ec68a0100000000ffffffff02202cb206000000001976a9148280b37df378db99f66f85c95a783a76ac7a6d5988ac9093510d000000001976a9143bde42dbee7e4dbe6a21b2d50ce2f0167faa815988ac000247304402203609e17b84f6a7d30c80bfa610b5b4542f32a8a0d5447a12fb1366d7f01cc44a0220573a954c4518331561406f90300e8f3358f51928d43c212a8caed02de67eebee0121025476c2e83188368da1ff3e292e7acafcdb3566bb0ad253f62fc70f07aeeb635711000000")
    extract.case("70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f6187650000000107da00473044022074018ad4180097b873323c0015720b3684cc8123891048e7dbcd9b55ad679c99022073d369b740e3eb53dcefa33823c8070514ca55a7dd9544f157c167913261118c01483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae0001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e8870107232200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b20289030108da0400473044022062eb7a556107a7c73f45ac4ab5a1dddf6f7075fb1275969a7f383efff784bcb202200c05dbb7470dbf2f08557dd356c7325c1ed30913e996cd3840945db12228da5f01473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d20147522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae00220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000", "0200000000010258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd7500000000da00473044022074018ad4180097b873323c0015720b3684cc8123891048e7dbcd9b55ad679c99022073d369b740e3eb53dcefa33823c8070514ca55a7dd9544f157c167913261118c01483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752aeffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d01000000232200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b2028903ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f000400473044022062eb7a556107a7c73f45ac4ab5a1dddf6f7075fb1275969a7f383efff784bcb202200c05dbb7470dbf2f08557dd356c7325c1ed30913e996cd3840945db12228da5f01473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d20147522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae00000000")
    finalize.bad("70736274ff01009a020000000258e87a21b56daf0c23be8e7070456c336f7cbaa5c8757924f545887bb2abdd750000000000ffffffff838d0427d0ec650a68aa46bb0b098aea4422c071b2ca78352a077959d07cea1d0100000000ffffffff0270aaf00800000000160014d85c2b71d0060b09c9886aeb815e50991dda124d00e1f5050000000016001400aea9a2e5f0f876a588df5546e8742d1d87008f00000000000100bb0200000001aad73931018bd25f84ae400b68848be09db706eac2ac18298babee71ab656f8b0000000048473044022058f6fc7c6a33e1b31548d481c826c015bd30135aad42cd67790dab66d2ad243b02204a1ced2604c6735b6393e5b41691dd78b00f0c5942fb9f751856faa938157dba01feffffff0280f0fa020000000017a9140fb9463421696b82c833af241c78c17ddbde493487d0f20a270100000017a91429ca74f8a08f81999428185c97b5d852e4063f6187650000002202029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f473044022074018ad4180097b873323c0015720b3684cc8123891048e7dbcd9b55ad679c99022073d369b740e3eb53dcefa33823c8070514ca55a7dd9544f157c167913261118c01220202dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d7483045022100f61038b308dc1da865a34852746f015772934208c6d24454393cd99bdf2217770220056e675a675a6d0a02b85b14e5e29074d8a25a9b5760bea2816f661910a006ea01010304010000000104475221029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f2102dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d752ae2206029583bf39ae0a609747ad199addd634fa6108559d6c5cd39b4c2183f1ab96e07f10d90c6a4f000000800000008000000080220602dab61ff49a14db6a7d02b0cd1fbb78fc4b18312b5b4e54dae4dba2fbfef536d710d90c6a4f0000008000000080010000800001012000c2eb0b0000000017a914b7f5faf40e3d40a5a459b1db3535f2b72fa921e887220203089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc473044022062eb7a556107a7c73f45ac4ab5a1dddf6f7075fb1275969a7f383efff784bcb202200c05dbb7470dbf2f08557dd356c7325c1ed30913e996cd3840945db12228da5f012202023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e73473044022065f45ba5998b59a27ffe1a7bed016af1f1f90d54b3aa8f7450aa5f56a25103bd02207f724703ad1edb96680b284b56d4ffcb88f7fb759eabbe08aa30f29b851383d2010103040100000001042200208c2353173743b595dfb4a07b72ba8e42e3797da74e87fe7d9d7497e3b2028903010547522103089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc21023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7352ae2206023add904f3d6dcf59ddb906b0dee23529b7ffb9ed50e5e86151926860221f0e7310d90c6a4f000000800000008003000080220603089dc10c7ac6db54f91329af617333db388cead0c231f723379d1b99030b02dc10d90c6a4f00000080000000800200008000220203a9a4c37f5996d3aa25dbac6b570af0650394492942460b354753ed9eeca5877110d90c6a4f000000800000008004000080002202027f6399757d2eff55a136ad02c684b1838b6556e5f1b6b34282a94b6b5005109610d90c6a4f00000080000000800500008000")
    IO.print("all bitcoin checks pass")
