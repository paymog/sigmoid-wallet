# PSBT v0 (BIP174) with the Taproot fields of BIP371: key-value maps that keep every entry, and typed fields for signing.
import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import ./tx.bend as Tx

# One key-value pair. The first octet of the key is its type.
type Entry is Data:
  Entry{key: List<&2, Nat>, value: List<&2, Nat>}

# The global map, which holds the unsigned transaction, then one map per input and one per output.
type Psbt is Data:
  Psbt{global: List<&2, Entry>, inputs: List<&2, List<&2, Entry>>, outputs: List<&2, List<&2, Entry>>}

type Shape is Data:
  Shape{ins: Nat, outs: Nat}

def magic() -> List<&2, Nat>:
  [112n, 115n, 98n, 116n, 255n]

def entry(e: Entry) -> List<&2, Nat>:
  match e:
    case Entry{+k, +v}:
      Tx.cat(Tx.varbytes(k), Tx.varbytes(v))

# The entries of a map, then a zero octet.
def map(m: List<&2, Entry>) -> List<&2, Nat>:
  match m:
    case Nil{}:
      [0n]
    case Con{+e, t}:
      Tx.cat(entry(e), map(t))

def maps(ms: List<&2, List<&2, Entry>>) -> List<&2, Nat>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{+m, t}:
      Tx.cat(map(m), maps(t))

def serialize(+p: Psbt) -> List<&2, Nat>:
  match p:
    case Psbt{+g, +ins, +outs}:
      Tx.cat(magic(), Tx.cat(map(g), Tx.cat(maps(ins), maps(outs))))

# An empty key ends the map; any other key starts an entry.
def key.case(k: List<&2, Nat>, done: Maybe<&2, Tx.Got<List<&2, Entry>>>, more: Nat -> List<&2, Nat> -> Maybe<&2, Tx.Got<List<&2, Entry>>>) ->
  Maybe<&2, Tx.Got<List<&2, Entry>>>:
  match k:
    case Nil{}:
      done
    case Con{+x, +t}:
      more(x, t)

# At most f entries. The callers pass the input length, which bounds the entry count.
def rmap(f: Nat, bs: List<&2, Nat>) -> Maybe<&2, Tx.Got<List<&2, Entry>>>:
  match f:
    case 0n:
      None{}
    case 1n+g:
      Tx.then(List<&2, Nat>, List<&2, Entry>, Tx.rvarbytes(bs), +k => +r =>
        key.case(k, Some{Tx.Got{Nil{}, r}}, +x => +t =>
          Tx.then(List<&2, Nat>, List<&2, Entry>, Tx.rvarbytes(r), +v => +r2 =>
            Tx.then(List<&2, Entry>, List<&2, Entry>, rmap(g, r2), +es => +r3 =>
              Tx.give(List<&2, Entry>, Con{Entry{Con{x, t}, v}, es}, r3)))))

def rmaps(n: Nat, +bs: List<&2, Nat>) -> Maybe<&2, Tx.Got<List<&2, List<&2, Entry>>>>:
  match n:
    case 0n:
      Some{Tx.Got{Nil{}, bs}}
    case 1n+j:
      Tx.then(List<&2, Entry>, List<&2, List<&2, Entry>>, rmap(Tx.len(bs), bs), +m => +r =>
        Tx.then(List<&2, List<&2, Entry>>, List<&2, List<&2, Entry>>, rmaps(j, r), +ms => +r2 =>
          Tx.give(List<&2, List<&2, Entry>>, Con{m, ms}, r2)))

def same(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{+x, +s} Con{+y, +t}:
      Bool.and(Nat.is_eq(x, y), same(s, t))
    case _ _:
      False{}

# The value of key k in map m.
def get(m: List<&2, Entry>, +k: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match m:
    case Nil{}:
      None{}
    case Con{Entry{+key, +v}, t}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, same(key, k), Some{v}, get(t, k))

def has(m: List<&2, Entry>, +k: List<&2, Nat>) -> Bool:
  match m:
    case Nil{}:
      False{}
    case Con{Entry{+key, +v}, t}:
      Bool.or(same(key, k), has(t, k))

# The unsigned transaction is always in the legacy form, and it may have no inputs.
def unsigned.body(+v: Nat, m: Maybe<&2, Tx.Got<Tx.Body>>) -> Maybe<&2, Tx.Tx>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Got{Tx.Body{+xs, +ys}, +r}}:
      Tx.final(v, xs, ys, Tx.rle(4n, r))

def unsigned.tx(m: Maybe<&2, Tx.Got<Nat>>) -> Maybe<&2, Tx.Tx>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Got{+v, +r}}:
      unsigned.body(v, Tx.rbody(r))

def unsigned(bs: List<&2, Nat>) -> Maybe<&2, Tx.Tx>:
  unsigned.tx(Tx.rle(4n, bs))

def tx.of(v: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Tx.Tx>:
  match v:
    case None{}:
      None{}
    case Some{+bs}:
      unsigned(bs)

# The unsigned transaction of the global map.
def tx(+p: Psbt) -> Maybe<&2, Tx.Tx>:
  match p:
    case Psbt{+g, +ins, +outs}:
      tx.of(get(g, [0n]))

def shape.of(m: Maybe<&2, Tx.Tx>) -> Maybe<&2, Shape>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Tx{+v, +xs, +ys, +lt}}:
      Some{Shape{Tx.count(Tx.TxIn, xs), Tx.count(Tx.TxOut, ys)}}

# How many input and output maps follow the global map.
def shape(+g: List<&2, Entry>) -> Maybe<&2, Shape>:
  shape.of(tx.of(get(g, [0n])))

def len.in(+xs: List<&2, Nat>, +a: Nat, +b: Nat) -> Bool:
  Bool.or(Nat.is_eq(Tx.len(xs), a), Nat.is_eq(Tx.len(xs), b))

# A BIP32 origin: a 4-octet fingerprint and 4-octet path steps.
def origin(+v: List<&2, Nat>) -> Bool:
  Bool.and(Nat.is_le(4n, Tx.len(v)), Nat.is_eq(Nat.mod(Tx.len(v), 4n), 0n))

# A Taproot origin: a count of 32-octet leaf hashes, the hashes, then a BIP32 origin.
def tap.origin.r(m: Maybe<&2, Tx.Got<Nat>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Tx.Got{+n, +r}}:
      Bool.and(Nat.is_le(Nat.add(Nat.mul(n, 32n), 4n), Tx.len(r)), Nat.is_eq(Nat.mod(Nat.sub(Tx.len(r), Nat.mul(n, 32n)), 4n), 0n))

def tap.origin(v: List<&2, Nat>) -> Bool:
  tap.origin.r(Tx.rvarint(v))

def is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+x}:
      True{}

def exact(-A: Data, m: Maybe<&2, Tx.Got<A>>) -> Bool:
  match m:
    case Some{Tx.Got{+x, Nil{}}}:
      True{}
    case _:
      False{}

# The key has no data after its type.
def bare(t: List<&2, Nat>) -> Bool:
  match t:
    case Nil{}:
      True{}
    case Con{+x, +r}:
      False{}

def no_scripts(xs: List<&2, Tx.TxIn>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Tx.TxIn{+p, Nil{}, +q, Nil{}}, t}:
      no_scripts(t)
    case Con{Tx.TxIn{+p, +s, +q, +w}, t}:
      False{}

def unsigned.ok(m: Maybe<&2, Tx.Tx>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Tx.Tx{+v, +xs, +ys, +lt}}:
      no_scripts(xs)

def global.ok(+ty: Nat, +kd: List<&2, Nat>, +v: List<&2, Nat>) -> Bool:
  Bool.pick(Bool, Nat.is_eq(ty, 0n), Bool.and(bare(kd), unsigned.ok(unsigned(v))),
  Bool.pick(Bool, Nat.is_eq(ty, 1n), Bool.and(Nat.is_eq(Tx.len(kd), 78n), origin(v)),
  Bool.pick(Bool, Nat.is_eq(ty, 251n), Bool.and(bare(kd), same(v, [0n, 0n, 0n, 0n])),
  True{})))

def input.ok(+ty: Nat, +kd: List<&2, Nat>, +v: List<&2, Nat>) -> Bool:
  Bool.pick(Bool, Nat.is_eq(ty, 0n), Bool.and(bare(kd), is_some(Tx.Tx, Tx.parse(v))),
  Bool.pick(Bool, Nat.is_eq(ty, 1n), Bool.and(bare(kd), exact(Tx.TxOut, Tx.rtxout(v))),
  Bool.pick(Bool, Nat.is_eq(ty, 2n), len.in(kd, 33n, 65n),
  Bool.pick(Bool, Nat.is_eq(ty, 3n), Bool.and(bare(kd), Nat.is_eq(Tx.len(v), 4n)),
  Bool.pick(Bool, Bool.or(Nat.is_eq(ty, 4n), Bool.or(Nat.is_eq(ty, 5n), Nat.is_eq(ty, 7n))), bare(kd),
  Bool.pick(Bool, Nat.is_eq(ty, 6n), Bool.and(len.in(kd, 33n, 65n), origin(v)),
  Bool.pick(Bool, Nat.is_eq(ty, 8n), Bool.and(bare(kd), exact(List<&2, List<&2, Nat>>, Tx.rwitness(v))),
  Bool.pick(Bool, Nat.is_eq(ty, 19n), Bool.and(bare(kd), len.in(v, 64n, 65n)),
  Bool.pick(Bool, Nat.is_eq(ty, 20n), Bool.and(Nat.is_eq(Tx.len(kd), 64n), len.in(v, 64n, 65n)),
  Bool.pick(Bool, Nat.is_eq(ty, 21n), Bool.and(Nat.is_le(33n, Tx.len(kd)), Bool.and(Nat.is_le(Tx.len(kd), 4129n), Nat.is_eq(Nat.mod(Nat.sub(Tx.len(kd), 33n), 32n), 0n))),
  Bool.pick(Bool, Nat.is_eq(ty, 22n), Bool.and(Nat.is_eq(Tx.len(kd), 32n), tap.origin(v)),
  Bool.pick(Bool, Bool.or(Nat.is_eq(ty, 23n), Nat.is_eq(ty, 24n)), Bool.and(bare(kd), Nat.is_eq(Tx.len(v), 32n)),
  True{}))))))))))))

def output.ok(+ty: Nat, +kd: List<&2, Nat>, +v: List<&2, Nat>) -> Bool:
  Bool.pick(Bool, Bool.or(Nat.is_eq(ty, 0n), Bool.or(Nat.is_eq(ty, 1n), Nat.is_eq(ty, 6n))), bare(kd),
  Bool.pick(Bool, Nat.is_eq(ty, 2n), Bool.and(len.in(kd, 33n, 65n), origin(v)),
  Bool.pick(Bool, Nat.is_eq(ty, 5n), Bool.and(bare(kd), Nat.is_eq(Tx.len(v), 32n)),
  Bool.pick(Bool, Nat.is_eq(ty, 7n), Bool.and(Nat.is_eq(Tx.len(kd), 32n), tap.origin(v)),
  True{}))))

# Which map an entry is in: 0 global, 1 input, 2 output.
def typed.ok(+which: Nat, +ty: Nat, +kd: List<&2, Nat>, +v: List<&2, Nat>) -> Bool:
  Bool.pick(Bool, Nat.is_eq(which, 0n), global.ok(ty, kd, v), Bool.pick(Bool, Nat.is_eq(which, 1n), input.ok(ty, kd, v), output.ok(ty, kd, v)))

# Every entry is well formed for its type, and no key appears twice.
def map.ok(+which: Nat, m: List<&2, Entry>) -> Bool:
  match m:
    case Nil{}:
      True{}
    case Con{Entry{Nil{}, +v}, +t}:
      False{}
    case Con{Entry{Con{+ty, +kd}, +v}, +t}:
      Bool.and(Bool.not(has(t, Con{ty, kd})), Bool.and(typed.ok(which, ty, kd, v), map.ok(which, t)))

def maps.ok(+which: Nat, ms: List<&2, List<&2, Entry>>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{+m, t}:
      Bool.and(map.ok(which, m), maps.ok(which, t))

# The checks BIP174 and BIP371 put on each known key, and no duplicate keys.
def valid(+p: Psbt) -> Bool:
  match p:
    case Psbt{+g, +ins, +outs}:
      Bool.and(has(g, [0n]), Bool.and(map.ok(0n, g), Bool.and(maps.ok(1n, ins), maps.ok(2n, outs))))

def final.outs(+g: List<&2, Entry>, +ins: List<&2, List<&2, Entry>>, m: Maybe<&2, Tx.Got<List<&2, List<&2, Entry>>>>) -> Maybe<&2, Psbt>:
  match m:
    case Some{Tx.Got{+outs, Nil{}}}:
      Some{Psbt{g, ins, outs}}
    case _:
      None{}

def final.ins(+g: List<&2, Entry>, +no: Nat, m: Maybe<&2, Tx.Got<List<&2, List<&2, Entry>>>>) -> Maybe<&2, Psbt>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Got{+ins, +r}}:
      final.outs(g, ins, rmaps(no, r))

def body.shape(s: Maybe<&2, Shape>, +g: List<&2, Entry>, +r: List<&2, Nat>) -> Maybe<&2, Psbt>:
  match s:
    case None{}:
      None{}
    case Some{Shape{+ni, +no}}:
      final.ins(g, no, rmaps(ni, r))

def body(m: Maybe<&2, Tx.Got<List<&2, Entry>>>) -> Maybe<&2, Psbt>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Got{+g, +r}}:
      body.shape(shape(g), g, r)

def rawparse.magic(ok: Bool, +r: List<&2, Nat>) -> Maybe<&2, Psbt>:
  match ok:
    case True{}:
      body(rmap(Tx.len(r), r))
    case False{}:
      None{}

def rawparse.pre(m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Psbt>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Got{+pre, +r}}:
      rawparse.magic(same(pre, magic()), r)

# The magic octets, then the maps, as many as the unsigned transaction counts, with nothing after.
def rawparse(bs: List<&2, Nat>) -> Maybe<&2, Psbt>:
  rawparse.pre(Tx.rbytes(5n, bs))

def keep(m: Maybe<&2, Psbt>) -> Maybe<&2, Psbt>:
  match m:
    case None{}:
      None{}
    case Some{+p}:
      Bool.pick(Maybe<&2, Psbt>, valid(p), Some{p}, None{})

# The PSBT, or None when the octets are malformed or break a BIP174 or BIP371 rule.
def parse(+bs: List<&2, Nat>) -> Maybe<&2, Psbt>:
  keep(rawparse(bs))

def newer.field(m: List<&2, Entry>, +lo: Nat, +hi: Nat) -> Bool:
  match m:
    case Nil{}:
      False{}
    case Con{Entry{Con{+ty, _}, _}, rest}:
      (Nat.is_le(lo, ty) && Nat.is_le(ty, hi)) || newer.field(rest, lo, hi)
    case Con{_, rest}:
      newer.field(rest, lo, hi)

def newer.maps(ms: List<&2, List<&2, Entry>>, +lo: Nat, +hi: Nat) -> Bool:
  match ms:
    case Nil{}:
      False{}
    case Con{m, rest}:
      newer.field(m, lo, hi) || newer.maps(rest, lo, hi)

# BIP370 excludes the transaction-construction fields from PSBT v0.
def v0.only(p: Psbt) -> Bool:
  Psbt{g, ins, outs} = p
  Bool.not(newer.field(g, 2n, 6n) || newer.maps(ins, 14n, 18n) || newer.maps(outs, 3n, 4n))

# Typed fields for signing. Each getter reads one key type from a map; every other entry stays raw.
type PartialSig is Data:
  PartialSig{pubkey: List<&2, Nat>, sig: List<&2, Nat>}

# A BIP32 origin: a 4-octet master fingerprint and the path, one 32-bit index per step.
type Origin is Data:
  Origin{fingerprint: List<&2, Nat>, path: List<&2, Nat>}

type Derivation is Data:
  Derivation{pubkey: List<&2, Nat>, origin: Origin}

type TapDerivation is Data:
  TapDerivation{xonly: List<&2, Nat>, leaves: List<&2, List<&2, Nat>>, origin: Origin}

def whole(-A: Data, m: Maybe<&2, Tx.Got<A>>) -> Maybe<&2, A>:
  match m:
    case Some{Tx.Got{+x, Nil{}}}:
      Some{x}
    case _:
      None{}

def step.of(m: Maybe<&2, Tx.Got<Nat>>, rest: List<&2, Nat> -> List<&2, Nat>) -> List<&2, Nat>:
  match m:
    case None{}:
      Nil{}
    case Some{Tx.Got{+s, +r}}:
      Con{s, rest(r)}

def steps(n: Nat, bs: List<&2, Nat>) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      step.of(Tx.rle(4n, bs), r => steps(k, r))

def origin.of(m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Origin>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Got{+fp, +r}}:
      Some{Origin{fp, steps(Nat.div(Tx.len(r), 4n), r)}}

def origin.read(v: List<&2, Nat>) -> Maybe<&2, Origin>:
  origin.of(Tx.rbytes(4n, v))

def keydata(k: List<&2, Nat>) -> List<&2, Nat>:
  match k:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      t

def typed(+ty: Nat, k: List<&2, Nat>) -> Bool:
  match k:
    case Nil{}:
      False{}
    case Con{+x, +t}:
      Nat.is_eq(x, ty)

# The entries of map m whose key type is ty.
def of.type(+ty: Nat, m: List<&2, Entry>) -> List<&2, Entry>:
  match m:
    case Nil{}:
      Nil{}
    case Con{Entry{+k, +v}, t}:
      +rest = of.type(ty, t)
      Bool.pick(List<&2, Entry>, typed(ty, k), Con{Entry{k, v}, rest}, rest)

def partials(m: List<&2, Entry>) -> List<&2, PartialSig>:
  match m:
    case Nil{}:
      Nil{}
    case Con{Entry{+k, +v}, t}:
      Con{PartialSig{keydata(k), v}, partials(t)}

def derivation.of(+pk: List<&2, Nat>, m: Maybe<&2, Origin>, rest: List<&2, Derivation>) -> List<&2, Derivation>:
  match m:
    case None{}:
      rest
    case Some{+o}:
      Con{Derivation{pk, o}, rest}

def derivations.of(m: List<&2, Entry>) -> List<&2, Derivation>:
  match m:
    case Nil{}:
      Nil{}
    case Con{Entry{+k, +v}, t}:
      derivation.of(keydata(k), origin.read(v), derivations.of(t))

# n leaf hashes of 32 octets.
def leaves(n: Nat, bs: List<&2, Nat>) -> Maybe<&2, Tx.Got<List<&2, List<&2, Nat>>>>:
  match n:
    case 0n:
      Some{Tx.Got{Nil{}, bs}}
    case 1n+k:
      Tx.then(List<&2, Nat>, List<&2, List<&2, Nat>>, Tx.rbytes(32n, bs), +h => +r =>
        Tx.then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, leaves(k, r), +hs => +r2 =>
          Tx.give(List<&2, List<&2, Nat>>, Con{h, hs}, r2)))

def tap.of(+xo: List<&2, Nat>, +hs: List<&2, List<&2, Nat>>, m: Maybe<&2, Origin>, rest: List<&2, TapDerivation>) -> List<&2, TapDerivation>:
  match m:
    case None{}:
      rest
    case Some{+o}:
      Con{TapDerivation{xo, hs, o}, rest}

def tap.leaves(+xo: List<&2, Nat>, m: Maybe<&2, Tx.Got<List<&2, List<&2, Nat>>>>, rest: List<&2, TapDerivation>) -> List<&2, TapDerivation>:
  match m:
    case None{}:
      rest
    case Some{Tx.Got{+hs, +r}}:
      tap.of(xo, hs, origin.read(r), rest)

def tap.derivations.of(m: List<&2, Entry>) -> List<&2, TapDerivation>:
  match m:
    case Nil{}:
      Nil{}
    case Con{Entry{+k, +v}, t}:
      tap.leaves(keydata(k), Tx.then(Nat, List<&2, List<&2, Nat>>, Tx.rvarint(v), +n => +r => leaves(n, r)), tap.derivations.of(t))

def utxo.of(v: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Tx.Tx>:
  match v:
    case None{}:
      None{}
    case Some{+bs}:
      Tx.parse(bs)

def wutxo.of(v: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Tx.TxOut>:
  match v:
    case None{}:
      None{}
    case Some{+bs}:
      whole(Tx.TxOut, Tx.rtxout(bs))

def sighash.of(v: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Nat>:
  match v:
    case None{}:
      None{}
    case Some{+bs}:
      whole(Nat, Tx.rle(4n, bs))

# PSBT_IN_NON_WITNESS_UTXO: the whole transaction the input spends.
def in.non_witness_utxo(+m: List<&2, Entry>) -> Maybe<&2, Tx.Tx>:
  utxo.of(get(m, [0n]))

# PSBT_IN_WITNESS_UTXO: the output the input spends.
def in.witness_utxo(+m: List<&2, Entry>) -> Maybe<&2, Tx.TxOut>:
  wutxo.of(get(m, [1n]))

# PSBT_IN_PARTIAL_SIG: each public key and its signature.
def in.partial_sigs(+m: List<&2, Entry>) -> List<&2, PartialSig>:
  partials(of.type(2n, m))

# PSBT_IN_SIGHASH_TYPE.
def in.sighash_type(+m: List<&2, Entry>) -> Maybe<&2, Nat>:
  sighash.of(get(m, [3n]))

# PSBT_IN_BIP32_DERIVATION.
def in.bip32_derivations(+m: List<&2, Entry>) -> List<&2, Derivation>:
  derivations.of(of.type(6n, m))

# PSBT_IN_TAP_KEY_SIG: the Taproot key path signature.
def in.tap_key_sig(+m: List<&2, Entry>) -> Maybe<&2, List<&2, Nat>>:
  get(m, [19n])

# PSBT_IN_TAP_BIP32_DERIVATION.
def in.tap_bip32_derivations(+m: List<&2, Entry>) -> List<&2, TapDerivation>:
  tap.derivations.of(of.type(22n, m))

# PSBT_IN_TAP_INTERNAL_KEY: the x-only internal key.
def in.tap_internal_key(+m: List<&2, Entry>) -> Maybe<&2, List<&2, Nat>>:
  get(m, [23n])

# PSBT_OUT_BIP32_DERIVATION.
def out.bip32_derivations(+m: List<&2, Entry>) -> List<&2, Derivation>:
  derivations.of(of.type(2n, m))

# PSBT_OUT_TAP_INTERNAL_KEY.
def out.tap_internal_key(+m: List<&2, Entry>) -> Maybe<&2, List<&2, Nat>>:
  get(m, [5n])

# PSBT_OUT_TAP_BIP32_DERIVATION.
def out.tap_bip32_derivations(+m: List<&2, Entry>) -> List<&2, TapDerivation>:
  tap.derivations.of(of.type(7n, m))

# Map m with key k set to v: the entry is replaced in place, or added at the end.
def put(m: List<&2, Entry>, +k: List<&2, Nat>, +v: List<&2, Nat>) -> List<&2, Entry>:
  match m:
    case Nil{}:
      [Entry{k, v}]
    case Con{Entry{+k2, +v2}, +t}:
      Bool.pick(List<&2, Entry>, same(k2, k), Con{Entry{k, v}, t}, Con{Entry{k2, v2}, put(t, k, v)})

def in.add_partial_sig(m: List<&2, Entry>, +pubkey: List<&2, Nat>, +sig: List<&2, Nat>) -> List<&2, Entry>:
  put(m, Con{2n, pubkey}, sig)

def in.add_tap_key_sig(m: List<&2, Entry>, +sig: List<&2, Nat>) -> List<&2, Entry>:
  put(m, [19n], sig)

def nth(-A: Data, xs: List<&2, A>, i: Nat) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{+x, +t}:
      match i:
        case 0n:
          Some{x}
        case 1n+j:
          nth(A, t, j)

def set.nth(-A: Data, xs: List<&2, A>, i: Nat, +y: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      match i:
        case 0n:
          Con{y, t}
        case 1n+j:
          Con{x, set.nth(A, t, j, y)}

def input(+p: Psbt, +i: Nat) -> Maybe<&2, List<&2, Entry>>:
  match p:
    case Psbt{+g, +ins, +outs}:
      nth(List<&2, Entry>, ins, i)

def output(+p: Psbt, +i: Nat) -> Maybe<&2, List<&2, Entry>>:
  match p:
    case Psbt{+g, +ins, +outs}:
      nth(List<&2, Entry>, outs, i)

# p with input map i replaced by m.
def with_input(+p: Psbt, +i: Nat, +m: List<&2, Entry>) -> Psbt:
  match p:
    case Psbt{+g, +ins, +outs}:
      Psbt{g, set.nth(List<&2, Entry>, ins, i, m), outs}

def from.b64(m: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, Psbt>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      parse(Tx.of_bytes(b))

# The PSBT of a base64 string, the form wallets exchange.
def parse.base64(+s: String) -> Maybe<&2, Psbt>:
  from.b64(Bytes.from_base64(s))

def serialize.base64(+p: Psbt) -> String:
  Bytes.to_base64(Tx.to_bytes(serialize(p)))

def cleared(k: List<&2, Nat>) -> Bool:
  match k:
    case Nil{}:
      False{}
    case Con{+x, +t}:
      Bool.and(Nat.is_le(2n, x), Nat.is_le(x, 26n))

# The input map without the fields a finalizer clears: it keeps the UTXOs and unknown and proprietary fields.
def scrub(m: List<&2, Entry>) -> List<&2, Entry>:
  match m:
    case Nil{}:
      Nil{}
    case Con{Entry{+k, +v}, t}:
      +rest = scrub(t)
      Bool.pick(List<&2, Entry>, cleared(k), rest, Con{Entry{k, v}, rest})

def p2wpkh(s: List<&2, Nat>) -> Bool:
  match s:
    case Con{+a, Con{+b, +h}}:
      Bool.and(Nat.is_eq(a, 0n), Bool.and(Nat.is_eq(b, 20n), Nat.is_eq(Tx.len(h), 20n)))
    case _:
      False{}

def fin.wpkh(u: Maybe<&2, Tx.TxOut>, ps: List<&2, PartialSig>, +m: List<&2, Entry>) -> Maybe<&2, List<&2, Entry>>:
  match u ps:
    case Some{Tx.TxOut{+a, +s}} Con{PartialSig{+pk, +sig}, Nil{}}:
      Bool.pick(Maybe<&2, List<&2, Entry>>, p2wpkh(s), Some{put(scrub(m), [8n], Tx.witness([sig, pk]))}, None{})
    case _ _:
      None{}

def fin.tap(s: Maybe<&2, List<&2, Nat>>, +m: List<&2, Entry>) -> Maybe<&2, List<&2, Entry>>:
  match s:
    case None{}:
      fin.wpkh(in.witness_utxo(m), in.partial_sigs(m), m)
    case Some{+sig}:
      Some{put(scrub(m), [8n], Tx.witness([sig]))}

# The BIP174 input finalizer for a Taproot key path signature, or one P2WPKH partial signature.
# An input that already has a final scriptSig or witness stays as it is; any other input gives None.
def in.finalize(+m: List<&2, Entry>) -> Maybe<&2, List<&2, Entry>>:
  Bool.pick(Maybe<&2, List<&2, Entry>>, Bool.or(has(m, [7n]), has(m, [8n])), Some{m}, fin.tap(in.tap_key_sig(m), m))

def fin.cons(-A: Data, a: Maybe<&2, A>, b: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match a b:
    case Some{+x} Some{+xs}:
      Some{Con{x, xs}}
    case _ _:
      None{}

def fin.all(ms: List<&2, List<&2, Entry>>) -> Maybe<&2, List<&2, List<&2, Entry>>>:
  match ms:
    case Nil{}:
      Some{Nil{}}
    case Con{+m, t}:
      fin.cons(List<&2, Entry>, in.finalize(m), fin.all(t))

def fin.of(+g: List<&2, Entry>, +outs: List<&2, List<&2, Entry>>, m: Maybe<&2, List<&2, List<&2, Entry>>>) -> Maybe<&2, Psbt>:
  match m:
    case None{}:
      None{}
    case Some{+ins}:
      Some{Psbt{g, ins, outs}}

# p with every input finalized, or None when one input cannot be.
def finalize(+p: Psbt) -> Maybe<&2, Psbt>:
  match p:
    case Psbt{+g, +ins, +outs}:
      fin.of(g, outs, fin.all(ins))

def or.nil(m: Maybe<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match m:
    case None{}:
      Nil{}
    case Some{+x}:
      x

def wit.of(m: Maybe<&2, Tx.Got<List<&2, List<&2, Nat>>>>) -> List<&2, List<&2, Nat>>:
  match m:
    case Some{Tx.Got{+w, Nil{}}}:
      w
    case _:
      Nil{}

def ext.in(+pr: Tx.OutPoint, +q: Nat, +ss: Maybe<&2, List<&2, Nat>>, +ws: Maybe<&2, List<&2, Nat>>, rest: Maybe<&2, List<&2, Tx.TxIn>>) -> Maybe<&2, List<&2, Tx.TxIn>>:
  Bool.pick(Maybe<&2, List<&2, Tx.TxIn>>, Bool.or(is_some(List<&2, Nat>, ss), is_some(List<&2, Nat>, ws)),
    fin.cons(Tx.TxIn, Some{Tx.TxIn{pr, or.nil(ss), q, wit.of(Tx.rwitness(or.nil(ws)))}}, rest), None{})

def ext.ins(xs: List<&2, Tx.TxIn>, ms: List<&2, List<&2, Entry>>) -> Maybe<&2, List<&2, Tx.TxIn>>:
  match xs ms:
    case Nil{} Nil{}:
      Some{Nil{}}
    case Con{Tx.TxIn{+pr, +s, +q, +w}, xt} Con{+m, mt}:
      ext.in(pr, q, get(m, [7n]), get(m, [8n]), ext.ins(xt, mt))
    case _ _:
      None{}

def ext.wrap(+v: Nat, +ys: List<&2, Tx.TxOut>, +lt: Nat, m: Maybe<&2, List<&2, Tx.TxIn>>) -> Maybe<&2, Tx.Tx>:
  match m:
    case None{}:
      None{}
    case Some{+xs}:
      Some{Tx.Tx{v, xs, ys, lt}}

def ext.tx(m: Maybe<&2, Tx.Tx>, +ins: List<&2, List<&2, Entry>>) -> Maybe<&2, Tx.Tx>:
  match m:
    case None{}:
      None{}
    case Some{Tx.Tx{+v, +xs, +ys, +lt}}:
      ext.wrap(v, ys, lt, ext.ins(xs, ins))

# The BIP174 transaction extractor: the network transaction, or None unless every input has a final scriptSig or witness.
def extract(+p: Psbt) -> Maybe<&2, Tx.Tx>:
  match p:
    case Psbt{+g, +ins, +outs}:
      ext.tx(tx.of(get(g, [0n])), ins)
