import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ./tx.bend as Btc
import ./sighash.bend as Sig
import ./psbt.bend as Psbt
import ./address.bend as Addr
import ./bip39.bend as Bip39
import ./bip32.bend as Bip32

# A and B. A Data pair, so a proof can use it more than once.
def Both(A: Data, B: Data) -> Data:
  +Sigma<A, _ => B>

# Every value is an octet, below 256.
def Octets(xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, t}:
      Both(MNat.lt(x, 256n), Octets(t))

# A 32-bit field: it fits in 4 octets.
def W32(+x: Nat) -> Data:
  {Btc.fits(4n, x) == True{} : Bool}

# Octets whose count fits a 32-bit CompactSize.
def Sized(+xs: List<&2, Nat>) -> Data:
  Both(Octets(xs), W32(Btc.len(xs)))

def Items(ws: List<&2, List<&2, Nat>>) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{+w, t}:
      Both(Sized(w), Items(t))

def Stack(+ws: List<&2, List<&2, Nat>>) -> Data:
  Both(Items(ws), W32(Btc.count(List<&2, Nat>, ws)))

def In(i: Btc.TxIn) -> Data:
  match i:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +script, +seq, +w}:
      Both({Btc.len(txid) == 32n : Nat}, Both(Octets(txid), Both(W32(vout), Both(Sized(script), Both(W32(seq), Stack(w))))))

def Out(o: Btc.TxOut) -> Data:
  match o:
    case Btc.TxOut{Btc.Sats{+hi, +lo}, +script}:
      Both(W32(hi), Both(W32(lo), Sized(script)))

def Ins(xs: List<&2, Btc.TxIn>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, t}:
      Both(In(x), Ins(t))

def Outs(ys: List<&2, Btc.TxOut>) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, t}:
      Both(Out(y), Outs(t))

# A transaction that Bitcoin can serialize: at least one input, and every field within its width.
def Valid(tx: Btc.Tx) -> Data:
  match tx:
    case Btc.Tx{+v, Nil{}, +ys, +lt}:
      Empty
    case Btc.Tx{+v, Con{+x, +xs}, +ys, +lt}:
      Both(W32(v), Both(W32(lt), Both(Ins(Con{x, xs}), Both(W32(Btc.count(Btc.TxIn, Con{x, xs})), Both(Outs(ys), W32(Btc.count(Btc.TxOut, ys)))))))

# Every valid transaction parses back from its serialization, legacy or SegWit.
law roundtrip:
  for +tx: Btc.Tx
  for ok: Valid(tx)
  {Btc.parse(Btc.serialize(tx)) == Some{tx} : Maybe<&2, Btc.Tx>}

# Parse accepts only the octets that serialize makes: whatever it parses serializes back to the same octets.
law canonical:
  for +bs: List<&2, Nat>
  for +tx: Btc.Tx
  for oct: Octets(bs)
  for h: {Btc.parse(bs) == Some{tx} : Maybe<&2, Btc.Tx>}
  {Btc.serialize(tx) == bs : List<&2, Nat>}

# Signature messages. A Hashed piece stands for its hash, so equal messages mean equal hashed octets.

# With ANYONECANPAY, a BIP143 message ignores every other input.
law acp_143:
  for +v: Nat
  for +pre: List<&2, Btc.TxIn>
  for +pre2: List<&2, Btc.TxIn>
  for +x: Btc.TxIn
  for +post: List<&2, Btc.TxIn>
  for +post2: List<&2, Btc.TxIn>
  for +outs: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +sc: List<&2, Nat>
  for +a: Btc.Sats
  for +t: Nat
  for e1: {Btc.count(Btc.TxIn, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxIn, pre2) == i : Nat}
  for h: {Sig.acp(t) == True{} : Bool}
  {Sig.bip143(Btc.Tx{v, List.append(&2, Btc.TxIn, pre, Con{x, post}), outs, lt}, i, sc, a, t) == Sig.bip143(Btc.Tx{v, List.append(&2, Btc.TxIn, pre2, Con{x, post2}), outs, lt}, i, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}

# With ANYONECANPAY, a BIP341 message ignores every other input and every other spent output.
law acp_341:
  for +v: Nat
  for +pre: List<&2, Btc.TxIn>
  for +pre2: List<&2, Btc.TxIn>
  for +x: Btc.TxIn
  for +post: List<&2, Btc.TxIn>
  for +post2: List<&2, Btc.TxIn>
  for +ppre: List<&2, Btc.TxOut>
  for +ppre2: List<&2, Btc.TxOut>
  for +p: Btc.TxOut
  for +ppost: List<&2, Btc.TxOut>
  for +ppost2: List<&2, Btc.TxOut>
  for +outs: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for e1: {Btc.count(Btc.TxIn, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxIn, pre2) == i : Nat}
  for e3: {Btc.count(Btc.TxOut, ppre) == i : Nat}
  for e4: {Btc.count(Btc.TxOut, ppre2) == i : Nat}
  for h: {Sig.acp(t) == True{} : Bool}
  {Sig.bip341(Btc.Tx{v, List.append(&2, Btc.TxIn, pre, Con{x, post}), outs, lt}, i, List.append(&2, Btc.TxOut, ppre, Con{p, ppost}), t, ax) == Sig.bip341(Btc.Tx{v, List.append(&2, Btc.TxIn, pre2, Con{x, post2}), outs, lt}, i, List.append(&2, Btc.TxOut, ppre2, Con{p, ppost2}), t, ax) : Maybe<&2, List<&2, Sig.Piece>>}

# With NONE, a BIP143 message ignores the outputs.
law none_143:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +outs: List<&2, Btc.TxOut>
  for +outs2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +sc: List<&2, Nat>
  for +a: Btc.Sats
  for +t: Nat
  for h: {Sig.base143(t) == 2n : Nat}
  {Sig.bip143(Btc.Tx{v, ins, outs, lt}, i, sc, a, t) == Sig.bip143(Btc.Tx{v, ins, outs2, lt}, i, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}

# With NONE, a BIP341 message ignores the outputs.
law none_341:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +outs: List<&2, Btc.TxOut>
  for +outs2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +prevs: List<&2, Btc.TxOut>
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for h: {Nat.mod(t, 4n) == 2n : Nat}
  {Sig.bip341(Btc.Tx{v, ins, outs, lt}, i, prevs, t, ax) == Sig.bip341(Btc.Tx{v, ins, outs2, lt}, i, prevs, t, ax) : Maybe<&2, List<&2, Sig.Piece>>}

# With SINGLE, a BIP143 message ignores every output but the one at the input's index.
law single_143:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +pre: List<&2, Btc.TxOut>
  for +pre2: List<&2, Btc.TxOut>
  for +o: Btc.TxOut
  for +post: List<&2, Btc.TxOut>
  for +post2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +sc: List<&2, Nat>
  for +a: Btc.Sats
  for +t: Nat
  for e1: {Btc.count(Btc.TxOut, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxOut, pre2) == i : Nat}
  for h: {Sig.base143(t) == 3n : Nat}
  {Sig.bip143(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}), lt}, i, sc, a, t) == Sig.bip143(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre2, Con{o, post2}), lt}, i, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}

# With SINGLE, a BIP341 message ignores every output but the one at the input's index.
law single_341:
  for +v: Nat
  for +ins: List<&2, Btc.TxIn>
  for +pre: List<&2, Btc.TxOut>
  for +pre2: List<&2, Btc.TxOut>
  for +o: Btc.TxOut
  for +post: List<&2, Btc.TxOut>
  for +post2: List<&2, Btc.TxOut>
  for +lt: Nat
  for +i: Nat
  for +prevs: List<&2, Btc.TxOut>
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for e1: {Btc.count(Btc.TxOut, pre) == i : Nat}
  for e2: {Btc.count(Btc.TxOut, pre2) == i : Nat}
  for h: {Nat.mod(t, 4n) == 3n : Nat}
  {Sig.bip341(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}), lt}, i, prevs, t, ax) == Sig.bip341(Btc.Tx{v, ins, List.append(&2, Btc.TxOut, pre2, Con{o, post2}), lt}, i, prevs, t, ax) : Maybe<&2, List<&2, Sig.Piece>>}

# An amount whose halves fit 32 bits.
def Amt(a: Btc.Sats) -> Data:
  match a:
    case Btc.Sats{+hi, +lo}:
      Both(W32(hi), W32(lo))

# Two BIP143 messages for the same input that are equal sign the same script code and the same amount.
law commits_143:
  for +tx: Btc.Tx
  for +i: Nat
  for +sc: List<&2, Nat>
  for +sc2: List<&2, Nat>
  for +a: Btc.Sats
  for +a2: Btc.Sats
  for +t: Nat
  for +m: List<&2, Sig.Piece>
  for ok: Both(W32(Btc.len(sc)), Both(W32(Btc.len(sc2)), Both(Amt(a), Amt(a2))))
  for h1: {Sig.bip143(tx, i, sc, a, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  for h2: {Sig.bip143(tx, i, sc2, a2, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats})

# Two BIP341 messages for the same input that are equal sign the same spent output: its amount and its script.
law commits_341:
  for +tx: Btc.Tx
  for +i: Nat
  for +prevs: List<&2, Btc.TxOut>
  for +prevs2: List<&2, Btc.TxOut>
  for +t: Nat
  for +ax: Maybe<&2, List<&2, Nat>>
  for +m: List<&2, Sig.Piece>
  for ok: Both(Outs(prevs), Outs(prevs2))
  for h1: {Sig.bip341(tx, i, prevs, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  for h2: {Sig.bip341(tx, i, prevs2, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}
  {Sig.at(Btc.TxOut, prevs, i) == Sig.at(Btc.TxOut, prevs2, i) : Maybe<&2, Btc.TxOut>}

# PSBT maps. A key is not empty, since an empty key ends a map.
def Key(k: List<&2, Nat>) -> Data:
  match k:
    case Nil{}:
      Empty
    case Con{+x, +t}:
      Unit

def EntryOK(e: Psbt.Entry) -> Data:
  match e:
    case Psbt.Entry{+k, +v}:
      Both(Key(k), Both(W32(Btc.len(k)), W32(Btc.len(v))))

def MapOK(m: List<&2, Psbt.Entry>) -> Data:
  match m:
    case Nil{}:
      Unit
    case Con{+e, t}:
      Both(EntryOK(e), MapOK(t))

def MapsOK(ms: List<&2, List<&2, Psbt.Entry>>) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{+m, t}:
      Both(MapOK(m), MapsOK(t))

# A PSBT that parse accepts: one map per input and output of its unsigned transaction, and every BIP174 and BIP371 rule kept.
def PsbtOK(p: Psbt.Psbt) -> Data:
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      Both(MapOK(g), Both(MapsOK(ins), Both(MapsOK(outs),
        Both({Psbt.shape(g) == Some{Psbt.Shape{Btc.count(List<&2, Psbt.Entry>, ins), Btc.count(List<&2, Psbt.Entry>, outs)}} : Maybe<&2, Psbt.Shape>},
          {Psbt.valid(Psbt.Psbt{g, ins, outs}) == True{} : Bool}))))

# Every valid PSBT, unknown keys included, parses back from its serialization.
law psbt_roundtrip:
  for +p: Psbt.Psbt
  for ok: PsbtOK(p)
  {Psbt.parse(Psbt.serialize(p)) == Some{p} : Maybe<&2, Psbt.Psbt>}

# Parse accepts only the octets that serialize makes.
law psbt_canonical:
  for +bs: List<&2, Nat>
  for +p: Psbt.Psbt
  for oct: Octets(bs)
  for h: {Psbt.parse(bs) == Some{p} : Maybe<&2, Psbt.Psbt>}
  {Psbt.serialize(p) == bs : List<&2, Nat>}

# k is not the key of any entry of m.
def Fresh(+k: List<&2, Nat>, m: List<&2, Psbt.Entry>) -> Type:
  match m:
    case Nil{}:
      Unit
    case Con{Psbt.Entry{+k2, +v}, t}:
      ({k == k2 : List<&2, Nat>} -> Empty) & Fresh(k, t)

def Distinct(m: List<&2, Psbt.Entry>) -> Type:
  match m:
    case Nil{}:
      Unit
    case Con{Psbt.Entry{+k, +v}, t}:
      Fresh(k, t) & Distinct(t)

def AllDistinct(ms: List<&2, List<&2, Psbt.Entry>>) -> Type:
  match ms:
    case Nil{}:
      Unit
    case Con{+m, t}:
      Distinct(m) & AllDistinct(t)

def PsbtDistinct(p: Psbt.Psbt) -> Type:
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      Distinct(g) & AllDistinct(ins) & AllDistinct(outs)

# No map of a parsed PSBT has the same key twice.
law psbt_distinct:
  for +bs: List<&2, Nat>
  for +p: Psbt.Psbt
  for h: {Psbt.parse(bs) == Some{p} : Maybe<&2, Psbt.Psbt>}
  PsbtDistinct(p)

# Every input of an unsigned transaction has an empty script and no witness.
def Bare(xs: List<&2, Btc.TxIn>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{Btc.TxIn{+o, +s, +q, +w}, t}:
      {s == Nil{} : List<&2, Nat>} & {w == Nil{} : List<&2, List<&2, Nat>>} & Bare(t)

# The unsigned transaction of a parsed PSBT has no scripts and no witnesses.
law psbt_unsigned:
  for +bs: List<&2, Nat>
  for +p: Psbt.Psbt
  for +tx: Btc.Tx
  for h: {Psbt.parse(bs) == Some{p} : Maybe<&2, Psbt.Psbt>}
  for e: {Psbt.tx(p) == Some{tx} : Maybe<&2, Btc.Tx>}
  Bare(Btc.inputs(tx))

# A signer's result for one input: a Taproot key path signature, or one P2WPKH signature with the output it spends.
type Signer is Data:
  TapKey{sig: List<&2, Nat>}
  Wpkh{sig: List<&2, Nat>, pubkey: List<&2, Nat>, value: Btc.Sats, hash: List<&2, Nat>}

def wpkh.out(+a: Btc.Sats, +h: List<&2, Nat>) -> Btc.TxOut:
  Btc.TxOut{a, Con{0n, Con{20n, h}}}

# The input map that the signer leaves.
def signed.map(s: Signer) -> List<&2, Psbt.Entry>:
  match s:
    case TapKey{+sig}:
      [Psbt.Entry{[19n], sig}]
    case Wpkh{+sig, +pk, +a, +h}:
      [Psbt.Entry{[1n], Btc.txout(wpkh.out(a, h))}, Psbt.Entry{Con{2n, pk}, sig}]

def signed.maps(ss: List<&2, Signer>) -> List<&2, List<&2, Psbt.Entry>>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, t}:
      Con{signed.map(s), signed.maps(t)}

# The witness that spends the input: [sig] for a Taproot key path, [sig, pubkey] for P2WPKH.
def stack.of(s: Signer) -> List<&2, List<&2, Nat>>:
  match s:
    case TapKey{+sig}:
      [sig]
    case Wpkh{+sig, +pk, +a, +h}:
      [sig, pk]

# The witness and the spent output serialize: each field fits its width, and the hash is 20 octets.
def SignerOK(s: Signer) -> Data:
  match s:
    case TapKey{+sig}:
      Stack([sig])
    case Wpkh{+sig, +pk, +a, +h}:
      Both(Stack([sig, pk]), Both(Out(wpkh.out(a, h)), {Btc.len(h) == 20n : Nat}))

def SignersOK(ss: List<&2, Signer>) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{+s, t}:
      Both(SignerOK(s), SignersOK(t))

# The inputs of the unsigned transaction, each with the witness of its signer and no scriptSig.
def witnessed(xs: List<&2, Btc.TxIn>, ss: List<&2, Signer>) -> List<&2, Btc.TxIn>:
  match xs ss:
    case Con{Btc.TxIn{+p, +sc, +q, +w}, xt} Con{+s, st}:
      Con{Btc.TxIn{p, Nil{}, q, stack.of(s)}, witnessed(xt, st)}
    case _ _:
      Nil{}

def fin.extract(m: Maybe<&2, Psbt.Psbt>) -> Maybe<&2, Btc.Tx>:
  match m:
    case None{}:
      None{}
    case Some{+p}:
      Psbt.extract(p)

def ins.of(p: Psbt.Psbt) -> List<&2, List<&2, Psbt.Entry>>:
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      ins

# A PSBT whose inputs each hold one signer's result finalizes and extracts to the unsigned transaction with each signer's witness.
law finalize_extract:
  for +g: List<&2, Psbt.Entry>
  for +ss: List<&2, Signer>
  for +outs: List<&2, List<&2, Psbt.Entry>>
  for +v: Nat
  for +xs: List<&2, Btc.TxIn>
  for +ys: List<&2, Btc.TxOut>
  for +lt: Nat
  for +ok: SignersOK(ss)
  for n: {Btc.count(Btc.TxIn, xs) == Btc.count(Signer, ss) : Nat}
  for e: {Psbt.tx(Psbt.Psbt{g, signed.maps(ss), outs}) == Some{Btc.Tx{v, xs, ys, lt}} : Maybe<&2, Btc.Tx>}
  {fin.extract(Psbt.finalize(Psbt.Psbt{g, signed.maps(ss), outs})) == Some{Btc.Tx{v, witnessed(xs, ss), ys, lt}} : Maybe<&2, Btc.Tx>}

# Finalizing changes only the input maps: the global map and the output maps stay.
law finalize_keeps:
  for +g: List<&2, Psbt.Entry>
  for +ins: List<&2, List<&2, Psbt.Entry>>
  for +outs: List<&2, List<&2, Psbt.Entry>>
  for +q: Psbt.Psbt
  for h: {Psbt.finalize(Psbt.Psbt{g, ins, outs}) == Some{q} : Maybe<&2, Psbt.Psbt>}
  {Psbt.Psbt{g, ins.of(q), outs} == q : Psbt.Psbt}

# Octets to 5-bit groups and back (BIP173 convertbits): 8 to 5 to 8 gives the octets back.
law convert_roundtrip:
  for +xs: List<&2, Nat>
  for oct: Octets(xs)
  {Addr.from5(Addr.to5(xs)) == Some{xs} : Maybe<&2, List<&2, Nat>>}

# 5 to 8 accepts only the groups that 8 to 5 makes.
law convert_canonical:
  for +ds: List<&2, Nat>
  for +xs: List<&2, Nat>
  for h: {Addr.from5(ds) == Some{xs} : Maybe<&2, List<&2, Nat>>}
  {Addr.to5(xs) == ds : List<&2, Nat>}

# A SegWit address decodes on any network with the same human-readable part to its witness version and program, and on no other network.
law segwit_roundtrip:
  for +n: Addr.Network
  for +n2: Addr.Network
  for +ver: Nat
  for +prog: List<&2, Nat>
  for oct: Octets(prog)
  for ok: {Addr.witness.ok(ver, prog) == True{} : Bool}
  {Addr.segwit.decode(n2, Addr.segwit.encode(n, ver, prog)) == Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Some{Addr.Witness{ver, prog}}, None{}) : Maybe<&2, Addr.Witness>}

# A P2PKH address decodes on any network with the same version octet to its key hash and checksum, and on no other network.
law p2pkh_roundtrip:
  for +n: Addr.Network
  for +n2: Addr.Network
  for +h: List<&2, Nat>
  for +c: List<&2, Nat>
  for oh: Octets(h)
  for oc: Octets(c)
  for lh: {Btc.len(h) == 20n : Nat}
  for lc: {Btc.len(c) == 4n : Nat}
  {Addr.p2pkh.decode(n2, Addr.p2pkh.encode(n, h, c)) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}

# Words that indices maps to positions in a word list map back to the same words.
law index_roundtrip:
  for +wl: List<&2, String>
  for +ws: List<&2, String>
  for +ix: List<&2, Nat>
  for e: {Bip39.indices(wl, ws) == Some{ix} : Maybe<&2, List<&2, Nat>>}
  {Bip39.words(wl, ix) == Some{ws} : Maybe<&2, List<&2, String>>}

# Entropy of every BIP39 strength, with checksum bits of the right length, comes back from its word indices.
law mnemonic_roundtrip:
  for +s: Bip39.Strength
  for +ent: List<&2, Nat>
  for +cs: List<&2, Nat>
  for oe: Octets(ent)
  for bc: {Addr.below(2n, cs) == True{} : Bool}
  for le: {Btc.len(ent) == Bip39.octets(s) : Nat}
  for lc: {Btc.len(cs) == Nat.div(Bip39.octets(s), 4n) : Nat}
  {Bip39.from_indices(Bip39.to_indices(ent, cs)) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}

# from_indices accepts only the word indices that to_indices makes.
law mnemonic_canonical:
  for +ix: List<&2, Nat>
  for +ent: List<&2, Nat>
  for +cs: List<&2, Nat>
  for e: {Bip39.from_indices(ix) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
  {Bip39.to_indices(ent, cs) == ix : List<&2, Nat>}

# A key that ext.read accepts: 32 private octets, or 33 public octets starting with 2 or 3.
def KeyOk(k: Bip32.Key) -> Data:
  match k:
    case Bip32.Private{+x}:
      {Btc.len(x) == 32n : Nat}
    case Bip32.Public{Nil{}}:
      Empty
    case Bip32.Public{Con{+b, +t}}:
      Both({Bool.or(Nat.is_eq(b, 2n), Nat.is_eq(b, 3n)) == True{} : Bool}, {Btc.len(t) == 32n : Nat})

def ExtOk(e: Bip32.Ext) -> Data:
  match e:
    case Bip32.Ext{+v, +d, +fp, +c, +cc, +k}:
      Both(W32(v), Both({Btc.len(fp) == 4n : Nat}, Both(W32(c), Both({Btc.len(cc) == 32n : Nat}, KeyOk(k)))))

# Every extended key with fields of the BIP32 sizes reads back from its 78 octets.
law ext_roundtrip:
  for +e: Bip32.Ext
  for h: ExtOk(e)
  {Bip32.ext.read(Bip32.ext.octets(e)) == Some{e} : Maybe<&2, Bip32.Ext>}

def Indices(p: List<&2, Bip32.Step>) -> Data:
  match p:
    case Nil{}:
      Unit
    case Con{Bip32.Step{+i, +h}, t}:
      Both(MNat.lt(i, 2147483648n), Indices(t))

# Every path with indices below 2^31 reads back from its text.
law path_roundtrip:
  for +p: List<&2, Bip32.Step>
  for h: Indices(p)
  {Bip32.path.read(Bip32.path.show(p)) == Some{p} : Maybe<&2, List<&2, Bip32.Step>>}
