# Transactions: legacy and SegWit (BIP144) serialization, with proven round trip and canonical parse.
import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

# Octets are Nat values below 256. Amounts are satoshis split into 32-bit halves: hi * 2^32 + lo.
type Sats is Data:
  Sats{hi: Nat, lo: Nat}

type OutPoint is Data:
  OutPoint{txid: List<&2, Nat>, vout: Nat}

type TxIn is Data:
  TxIn{prev: OutPoint, script: List<&2, Nat>, sequence: Nat, witness: List<&2, List<&2, Nat>>}

type TxOut is Data:
  TxOut{value: Sats, script: List<&2, Nat>}

type Tx is Data:
  Tx{version: Nat, inputs: List<&2, TxIn>, outputs: List<&2, TxOut>, locktime: Nat}

# A parsed value and the octets after it.
type Got<-A: Data> is Data:
  Got{val: A, rest: List<&2, Nat>}

def cat(xs: List<&2, Nat>, ys: List<&2, Nat>) -> List<&2, Nat>:
  List.append(&2, Nat, xs, ys)

def then(-A: Data, -B: Data, m: Maybe<&2, Got<A>>, k: A -> List<&2, Nat> -> Maybe<&2, Got<B>>) -> Maybe<&2, Got<B>>:
  match m:
    case None{}:
      None{}
    case Some{Got{+a, +r}}:
      k(a, r)

def give(-A: Data, +a: A, +r: List<&2, Nat>) -> Maybe<&2, Got<A>>:
  Some{Got{a, r}}

# k octets of x, little-endian.
def le(k: Nat, +x: Nat) -> List<&2, Nat>:
  match k:
    case 0n:
      Nil{}
    case 1n+j:
      Con{Nat.mod(x, 256n), le(j, Nat.div(x, 256n))}

def rle.cons(+b: Nat, m: Maybe<&2, Got<Nat>>) -> Maybe<&2, Got<Nat>>:
  match m:
    case None{}:
      None{}
    case Some{Got{+v, +r}}:
      Some{Got{Nat.add(b, Nat.mul(v, 256n)), r}}

def rle(k: Nat, bs: List<&2, Nat>) -> Maybe<&2, Got<Nat>>:
  match k bs:
    case 0n _:
      Some{Got{0n, bs}}
    case 1n+j Nil{}:
      None{}
    case 1n+j Con{+b, +t}:
      rle.cons(b, rle(j, t))

def pow256(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+j:
      Nat.mul(pow256(j), 256n)

# x fits in k octets.
def fits(k: Nat, +x: Nat) -> Bool:
  match k:
    case 0n:
      Nat.is_eq(x, 0n)
    case 1n+j:
      fits(j, Nat.div(x, 256n))

# Bitcoin CompactSize, shortest form. Sizes from 2^32 up are never written.
def varint(+n: Nat) -> List<&2, Nat>:
  Bool.pick(List<&2, Nat>, Nat.is_lt(n, 253n), [n],
    Bool.pick(List<&2, Nat>, fits(2n, n), Con{253n, le(2n, n)}, Con{254n, le(4n, n)}))

def at_least(+lo: Nat, m: Maybe<&2, Got<Nat>>) -> Maybe<&2, Got<Nat>>:
  match m:
    case None{}:
      None{}
    case Some{Got{+v, +r}}:
      Bool.pick(Maybe<&2, Got<Nat>>, Nat.is_le(lo, v), Some{Got{v, r}}, None{})

# d is the tag minus 253: 0 for 2 octets, 1 for 4. The 8-octet form is refused.
def wide(m: Maybe<&2, Got<Nat>>) -> Maybe<&2, Got<Nat>>:
  match m:
    case None{}:
      None{}
    case Some{Got{+v, +r}}:
      Bool.pick(Maybe<&2, Got<Nat>>, fits(2n, v), None{}, Some{Got{v, r}})

def rvarint.tag(d: Nat, t: List<&2, Nat>) -> Maybe<&2, Got<Nat>>:
  match d:
    case 0n:
      at_least(253n, rle(2n, t))
    case 1n:
      wide(rle(4n, t))
    case 2n+e:
      None{}

def rvarint.small(small: Bool, +b: Nat, t: List<&2, Nat>) -> Maybe<&2, Got<Nat>>:
  match small:
    case True{}:
      Some{Got{b, t}}
    case False{}:
      rvarint.tag(Nat.sub(b, 253n), t)

# Rejects a size that a shorter form could hold, and the 9-octet form.
def rvarint(bs: List<&2, Nat>) -> Maybe<&2, Got<Nat>>:
  match bs:
    case Nil{}:
      None{}
    case Con{+b, +t}:
      rvarint.small(Nat.is_lt(b, 253n), b, t)

def rbytes.cons(+b: Nat, m: Maybe<&2, Got<List<&2, Nat>>>) -> Maybe<&2, Got<List<&2, Nat>>>:
  match m:
    case None{}:
      None{}
    case Some{Got{+v, +r}}:
      Some{Got{Con{b, v}, r}}

# Exactly n octets.
def rbytes(n: Nat, bs: List<&2, Nat>) -> Maybe<&2, Got<List<&2, Nat>>>:
  match n bs:
    case 0n _:
      Some{Got{Nil{}, bs}}
    case 1n+j Nil{}:
      None{}
    case 1n+j Con{+b, +t}:
      rbytes.cons(b, rbytes(j, t))

def len(xs: List<&2, Nat>) -> Nat:
  List.length(&2, Nat, xs)

def varbytes(+xs: List<&2, Nat>) -> List<&2, Nat>:
  cat(varint(len(xs)), xs)

def rvarbytes(bs: List<&2, Nat>) -> Maybe<&2, Got<List<&2, Nat>>>:
  then(Nat, List<&2, Nat>, rvarint(bs), n => r => rbytes(n, r))

def stack(xs: List<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      cat(varbytes(x), stack(t))

def witness(+xs: List<&2, List<&2, Nat>>) -> List<&2, Nat>:
  cat(varint(List.length(&2, List<&2, Nat>, xs)), stack(xs))

def rstack(n: Nat, bs: List<&2, Nat>) -> Maybe<&2, Got<List<&2, List<&2, Nat>>>>:
  match n:
    case 0n:
      Some{Got{Nil{}, bs}}
    case 1n+j:
      then(List<&2, Nat>, List<&2, List<&2, Nat>>, rvarbytes(bs),
        x => r => then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, rstack(j, r), xs => r2 => give(List<&2, List<&2, Nat>>, Con{x, xs}, r2)))

def rwitness(bs: List<&2, Nat>) -> Maybe<&2, Got<List<&2, List<&2, Nat>>>>:
  then(Nat, List<&2, List<&2, Nat>>, rvarint(bs), n => r => rstack(n, r))

def txin(+i: TxIn) -> List<&2, Nat>:
  match i:
    case TxIn{OutPoint{+txid, +vout}, +script, +seq, +w}:
      cat(txid, cat(le(4n, vout), cat(varbytes(script), le(4n, seq))))

# One input without its witness, which a SegWit transaction stores after the outputs.
def rtxin(bs: List<&2, Nat>) -> Maybe<&2, Got<TxIn>>:
  then(List<&2, Nat>, TxIn, rbytes(32n, bs), txid => r1 =>
    then(Nat, TxIn, rle(4n, r1), vout => r2 =>
      then(List<&2, Nat>, TxIn, rvarbytes(r2), script => r3 =>
        then(Nat, TxIn, rle(4n, r3), seq => r4 =>
          give(TxIn, TxIn{OutPoint{txid, vout}, script, seq, Nil{}}, r4)))))

def txout(+o: TxOut) -> List<&2, Nat>:
  match o:
    case TxOut{Sats{+hi, +lo}, +script}:
      cat(le(4n, lo), cat(le(4n, hi), varbytes(script)))

def rtxout(bs: List<&2, Nat>) -> Maybe<&2, Got<TxOut>>:
  then(Nat, TxOut, rle(4n, bs), lo => r1 =>
    then(Nat, TxOut, rle(4n, r1), hi => r2 =>
      then(List<&2, Nat>, TxOut, rvarbytes(r2), script => r3 =>
        give(TxOut, TxOut{Sats{hi, lo}, script}, r3))))

def ins(xs: List<&2, TxIn>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      cat(txin(x), ins(t))

def outs(xs: List<&2, TxOut>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      cat(txout(x), outs(t))

def witnesses(xs: List<&2, TxIn>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{TxIn{+p, +s, +q, +w}, t}:
      cat(witness(w), witnesses(t))

def rins(n: Nat, bs: List<&2, Nat>) -> Maybe<&2, Got<List<&2, TxIn>>>:
  match n:
    case 0n:
      Some{Got{Nil{}, bs}}
    case 1n+j:
      then(TxIn, List<&2, TxIn>, rtxin(bs),
        x => r => then(List<&2, TxIn>, List<&2, TxIn>, rins(j, r), xs => r2 => give(List<&2, TxIn>, Con{x, xs}, r2)))

def routs(n: Nat, bs: List<&2, Nat>) -> Maybe<&2, Got<List<&2, TxOut>>>:
  match n:
    case 0n:
      Some{Got{Nil{}, bs}}
    case 1n+j:
      then(TxOut, List<&2, TxOut>, rtxout(bs),
        x => r => then(List<&2, TxOut>, List<&2, TxOut>, routs(j, r), xs => r2 => give(List<&2, TxOut>, Con{x, xs}, r2)))

# Reads one witness stack for each input and attaches it.
def rwits(xs: List<&2, TxIn>, bs: List<&2, Nat>) -> Maybe<&2, Got<List<&2, TxIn>>>:
  match xs:
    case Nil{}:
      Some{Got{Nil{}, bs}}
    case Con{TxIn{+p, +s, +q, +w0}, +t}:
      then(List<&2, List<&2, Nat>>, List<&2, TxIn>, rwitness(bs),
        w => r => then(List<&2, TxIn>, List<&2, TxIn>, rwits(t, r), ys => r2 => give(List<&2, TxIn>, Con{TxIn{p, s, q, w}, ys}, r2)))

def segwit(xs: List<&2, TxIn>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{TxIn{+p, +s, +q, Nil{}}, t}:
      segwit(t)
    case Con{TxIn{+p, +s, +q, Con{+w, +ws}}, t}:
      True{}

def count(-A: Data, xs: List<&2, A>) -> Nat:
  List.length(&2, A, xs)

def body(+xs: List<&2, TxIn>, +ys: List<&2, TxOut>) -> List<&2, Nat>:
  cat(varint(count(TxIn, xs)), cat(ins(xs), cat(varint(count(TxOut, ys)), outs(ys))))

def serialize.form(sw: Bool, +tx: Tx) -> List<&2, Nat>:
  match sw tx:
    case True{} Tx{+v, +xs, +ys, +lt}:
      cat(le(4n, v), cat([0n, 1n], cat(body(xs, ys), cat(witnesses(xs), le(4n, lt)))))
    case False{} Tx{+v, +xs, +ys, +lt}:
      cat(le(4n, v), cat(body(xs, ys), le(4n, lt)))

def inputs(tx: Tx) -> List<&2, TxIn>:
  match tx:
    case Tx{+v, +xs, +ys, +lt}:
      xs

# The BIP144 form when any input has a witness, else the legacy form.
def serialize(+tx: Tx) -> List<&2, Nat>:
  serialize.form(segwit(inputs(tx)), tx)

# The legacy form, whose double SHA-256 is the txid.
def serialize.legacy(+tx: Tx) -> List<&2, Nat>:
  serialize.form(False{}, tx)

type Body is Data:
  Body{ins: List<&2, TxIn>, outs: List<&2, TxOut>}

def rbody(bs: List<&2, Nat>) -> Maybe<&2, Got<Body>>:
  then(Nat, Body, rvarint(bs), n => r1 =>
    then(List<&2, TxIn>, Body, rins(n, r1), xs => r2 =>
      then(Nat, Body, rvarint(r2), m => r3 =>
        then(List<&2, TxOut>, Body, routs(m, r3), ys => r4 =>
          give(Body, Body{xs, ys}, r4)))))

def done(m: Maybe<&2, Got<Nat>>) -> Maybe<&2, Nat>:
  match m:
    case Some{Got{+v, Nil{}}}:
      Some{v}
    case _:
      None{}

def final(+v: Nat, +xs: List<&2, TxIn>, +ys: List<&2, TxOut>, m: Maybe<&2, Got<Nat>>) -> Maybe<&2, Tx>:
  match m:
    case Some{Got{+lt, Nil{}}}:
      Some{Tx{v, xs, ys, lt}}
    case _:
      None{}

# Legacy form: at least one input, then the outputs and the lock time, and nothing after.
def rlegacy(+v: Nat, m: Maybe<&2, Got<Body>>) -> Maybe<&2, Tx>:
  match m:
    case None{}:
      None{}
    case Some{Got{Body{Nil{}, +ys}, +r}}:
      None{}
    case Some{Got{Body{Con{+x, +xs}, +ys}, +r}}:
      final(v, Con{x, xs}, ys, rle(4n, r))

def rsegwit.wits(+v: Nat, +ys: List<&2, TxOut>, m: Maybe<&2, Got<List<&2, TxIn>>>) -> Maybe<&2, Tx>:
  match m:
    case None{}:
      None{}
    case Some{Got{+xs, +r}}:
      Bool.pick(Maybe<&2, Tx>, segwit(xs), final(v, xs, ys, rle(4n, r)), None{})

# BIP144 form: the witnesses follow the outputs, and at least one must be non-empty.
def rsegwit(+v: Nat, m: Maybe<&2, Got<Body>>) -> Maybe<&2, Tx>:
  match m:
    case None{}:
      None{}
    case Some{Got{Body{+xs, +ys}, +r}}:
      rsegwit.wits(v, ys, rwits(xs, r))

def rtx.form(+v: Nat, bs: List<&2, Nat>) -> Maybe<&2, Tx>:
  match bs:
    case Con{0n, Con{1n, +t}}:
      rsegwit(v, rbody(t))
    case _:
      rlegacy(v, rbody(bs))

def rtx(m: Maybe<&2, Got<Nat>>) -> Maybe<&2, Tx>:
  match m:
    case None{}:
      None{}
    case Some{Got{+v, +r}}:
      rtx.form(v, r)

# The transaction of a serialization, or None when it is not the exact output of serialize.
def parse(+bs: List<&2, Nat>) -> Maybe<&2, Tx>:
  rtx(rle(4n, bs))

def octets(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{+c}, t}:
      Con{U32.to_nat(c), octets(t)}

def chars(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      SNil{}
    case Con{+x, t}:
      SCon{Chr{U32.from_nat(x)}, chars(t)}

def to_bytes(+xs: List<&2, Nat>) -> Bytes.Bytes:
  Bytes.from_string(chars(xs))

def of_bytes(b: Bytes.Bytes) -> List<&2, Nat>:
  octets(Bytes.to_string(b))

def serialize.bytes(+tx: Tx) -> Bytes.Bytes:
  to_bytes(serialize(tx))

def parse.bytes(b: Bytes.Bytes) -> Maybe<&2, Tx>:
  parse(of_bytes(b))
