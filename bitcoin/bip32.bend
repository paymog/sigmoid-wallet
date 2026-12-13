# BIP32 derivation paths and the 78-octet extended key encoding.
import Base
import ./tx.bend as Tx
import ./address.bend as Addr
import bend-kit-base58@0.1.0.1/base58.bend as B58

# One path step: an index below 2^31, hardened or not.
type Step is Data:
  Step{index: Nat, hard: Bool}

# The decimal digits of n, the least significant first, unless stop. n < f gives enough fuel.
def digits(f: Nat, stop: Bool, +n: Nat) -> List<&2, Nat>:
  match f stop:
    case 0n _:
      Nil{}
    case 1n+g True{}:
      Nil{}
    case 1n+g False{}:
      +q = Nat.div(n, 10n)
      Con{Nat.mod(n, 10n), digits(g, Nat.is_eq(q, 0n), q)}

def ascii(ds: List<&2, Nat>) -> List<&2, Nat>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, t}:
      Con{Nat.add(48n, d), ascii(t)}

# The decimal text of n, as octets.
def decimal(+n: Nat) -> List<&2, Nat>:
  List.reverse(&2, Nat, ascii(digits(1n+n, False{}, n)))

def mark(h: Bool) -> List<&2, Nat>:
  match h:
    case True{}:
      [39n]
    case False{}:
      Nil{}

def segment(s: Step) -> List<&2, Nat>:
  match s:
    case Step{+i, +h}:
      Tx.cat(decimal(i), mark(h))

def steps(p: List<&2, Step>) -> List<&2, Nat>:
  match p:
    case Nil{}:
      Nil{}
    case Con{+s, t}:
      Con{47n, Tx.cat(segment(s), steps(t))}

# The path as octets of text such as m/84'/1'/0'/0/5.
def path.octets(p: List<&2, Step>) -> List<&2, Nat>:
  Con{109n, steps(p)}

type Cut is Data:
  Cut{word: List<&2, Nat>, words: List<&2, List<&2, Nat>>}

def cut.step(slash: Bool, +c: Nat, k: Cut) -> Cut:
  match slash k:
    case True{} Cut{+w, +ws}:
      Cut{Nil{}, Con{w, ws}}
    case False{} Cut{+w, +ws}:
      Cut{Con{c, w}, ws}

def cut(xs: List<&2, Nat>) -> Cut:
  match xs:
    case Nil{}:
      Cut{Nil{}, Nil{}}
    case Con{+c, t}:
      cut.step(Nat.is_eq(c, 47n), c, cut(t))

def value(ds: List<&2, Nat>) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{+d, t}:
      Nat.add(Nat.sub(d, 48n), Nat.mul(10n, value(t)))

def is_digit(+c: Nat) -> Bool:
  Bool.and(Nat.is_lt(47n, c), Nat.is_lt(c, 58n))

def all_digits(ds: List<&2, Nat>) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{+d, t}:
      Bool.and(is_digit(d), all_digits(t))

# A decimal number, the least significant digit first. Refuses no digits, a non-digit, and 2^31 or more.
def number(+h: Bool, +ds: List<&2, Nat>) -> Maybe<&2, Step>:
  +n = value(ds)
  Bool.pick(Maybe<&2, Step>, Bool.and(Bool.not(Nat.is_eq(Tx.len(ds), 0n)), Bool.and(all_digits(ds), Nat.is_lt(n, 2147483648n))), Some{Step{n, h}}, None{})

def step.rev(r: List<&2, Nat>) -> Maybe<&2, Step>:
  match r:
    case Nil{}:
      None{}
    case Con{+c, +t}:
      Bool.pick(Maybe<&2, Step>, Nat.is_eq(c, 39n), number(True{}, t), number(False{}, Con{c, t}))

def step.of(seg: List<&2, Nat>) -> Maybe<&2, Step>:
  step.rev(List.reverse(&2, Nat, seg))

def steps.cons(m: Maybe<&2, Step>, r: Maybe<&2, List<&2, Step>>) -> Maybe<&2, List<&2, Step>>:
  match m r:
    case Some{+s} Some{+ss}:
      Some{Con{s, ss}}
    case _ _:
      None{}

def steps.of(segs: List<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Step>>:
  match segs:
    case Nil{}:
      Some{Nil{}}
    case Con{+g, t}:
      steps.cons(step.of(g), steps.of(t))

def path.cut(k: Cut) -> Maybe<&2, List<&2, Step>>:
  match k:
    case Cut{Nil{}, +ws}:
      steps.of(ws)
    case Cut{Con{+c, +t}, +ws}:
      None{}

# A path from octets of text such as m/84'/1'/0'/0/5, or None.
def path.read.octets(xs: List<&2, Nat>) -> Maybe<&2, List<&2, Step>>:
  match xs:
    case Con{+m, +t}:
      Bool.pick(Maybe<&2, List<&2, Step>>, Nat.is_eq(m, 109n), path.cut(cut(t)), None{})
    case Nil{}:
      None{}

# Four octets, the most significant first, of a number below 2^32.
def be4(+x: Nat) -> List<&2, Nat>:
  List.reverse(&2, Nat, Tx.le(4n, x))

def be.val(m: Maybe<&2, Tx.Got<Nat>>) -> Nat:
  match m:
    case Some{Tx.Got{+x, +r}}:
      x
    case None{}:
      0n

def be.of(ys: List<&2, Nat>) -> Nat:
  be.val(Tx.rle(4n, List.reverse(&2, Nat, ys)))

# A private key is 32 octets. A public key is 33 octets, compressed SEC1.
type Key is Data:
  Private{key: List<&2, Nat>}
  Public{key: List<&2, Nat>}

# An extended key (BIP32): version, depth, parent fingerprint (4 octets), child number, chain code (32 octets), and key.
type Ext is Data:
  Ext{version: Nat, depth: Nat, parent: List<&2, Nat>, child: Nat, chain: List<&2, Nat>, key: Key}

def key.octets(k: Key) -> List<&2, Nat>:
  match k:
    case Private{+x}:
      Con{0n, x}
    case Public{+x}:
      x

# The 78-octet serialization of an extended key.
def ext.octets(e: Ext) -> List<&2, Nat>:
  match e:
    case Ext{+v, +d, +fp, +c, +cc, +k}:
      Tx.cat(be4(v), Con{d, Tx.cat(fp, Tx.cat(be4(c), Tx.cat(cc, key.octets(k))))})

def key.of(ks: List<&2, Nat>) -> Maybe<&2, Key>:
  match ks:
    case Nil{}:
      None{}
    case Con{+b, +t}:
      Bool.pick(Maybe<&2, Key>, Nat.is_eq(b, 0n), Some{Private{t}},
        Bool.pick(Maybe<&2, Key>, Bool.or(Nat.is_eq(b, 2n), Nat.is_eq(b, 3n)), Some{Public{Con{b, t}}}, None{}))

def ext.of(+v: Nat, +d: Nat, +fp: List<&2, Nat>, +c: Nat, +cc: List<&2, Nat>, m: Maybe<&2, Key>) -> Maybe<&2, Ext>:
  match m:
    case Some{+k}:
      Some{Ext{v, d, fp, c, cc, k}}
    case None{}:
      None{}

def rd.key(+v: Nat, +d: Nat, +fp: List<&2, Nat>, +c: Nat, +cc: List<&2, Nat>, m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Ext>:
  match m:
    case Some{Tx.Got{+ks, Nil{}}}:
      ext.of(v, d, fp, c, cc, key.of(ks))
    case _:
      None{}

def rd.chain(+v: Nat, +d: Nat, +fp: List<&2, Nat>, +c: Nat, m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Ext>:
  match m:
    case Some{Tx.Got{+cc, +r}}:
      rd.key(v, d, fp, c, cc, Tx.rbytes(33n, r))
    case None{}:
      None{}

def rd.child(+v: Nat, +d: Nat, +fp: List<&2, Nat>, m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Ext>:
  match m:
    case Some{Tx.Got{+c, +r}}:
      rd.chain(v, d, fp, be.of(c), Tx.rbytes(32n, r))
    case None{}:
      None{}

def rd.parent(+v: Nat, +d: Nat, m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Ext>:
  match m:
    case Some{Tx.Got{+fp, +r}}:
      rd.child(v, d, fp, Tx.rbytes(4n, r))
    case None{}:
      None{}

def rd.depth(+v: Nat, r: List<&2, Nat>) -> Maybe<&2, Ext>:
  match r:
    case Con{+d, +t}:
      rd.parent(v, d, Tx.rbytes(4n, t))
    case Nil{}:
      None{}

def rd.version(m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Ext>:
  match m:
    case Some{Tx.Got{+v, +r}}:
      rd.depth(be.of(v), r)
    case None{}:
      None{}

# An extended key from exactly 78 octets, or None. A key octet string must start with 0 (private), 2, or 3 (public).
def ext.read(+bs: List<&2, Nat>) -> Maybe<&2, Ext>:
  rd.version(Tx.rbytes(4n, bs))

# The path text, such as m/84'/1'/0'/0/5.
def path.show(p: List<&2, Step>) -> String:
  B58.chars(path.octets(p))

# A path from text such as m/84'/1'/0'/0/5, or None. Each index must be below 2^31; ' marks a hardened step.
def path.read(+s: String) -> Maybe<&2, List<&2, Step>>:
  path.read.octets(B58.octets(s))

def version.ok(+v: Nat, k: Key) -> Bool:
  match k:
    case Private{+x}:
      Bool.or(Nat.is_eq(v, 76066276n), Nat.is_eq(v, 70615956n))
    case Public{+x}:
      Bool.or(Nat.is_eq(v, 76067358n), Nat.is_eq(v, 70617039n))

def all_zero(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, t}:
      Bool.and(Nat.is_eq(x, 0n), all_zero(t))

# The version is xprv or tprv for a private key and xpub or tpub for a public key, and a depth-0 key has a zero parent and child number.
def ext.valid(e: Ext) -> Bool:
  match e:
    case Ext{+v, +d, +fp, +c, +cc, +k}:
      Bool.and(version.ok(v, k), Bool.or(Bool.not(Nat.is_eq(d, 0n)), Bool.and(all_zero(fp), Nat.is_eq(c, 0n))))

def order() -> List<&2, Nat>:
  [255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n, 186n, 174n, 220n, 230n, 175n, 72n, 160n, 59n, 191n, 210n, 94n, 140n, 208n, 54n, 65n, 65n]

def lt.be(xs: List<&2, Nat>, ys: List<&2, Nat>) -> Bool:
  match xs ys:
    case Con{+x, xt} Con{+y, yt}:
      Bool.pick(Bool, Nat.is_eq(x, y), lt.be(xt, yt), Nat.is_lt(x, y))
    case _ _:
      False{}

# 32 octets that are a valid secret key: not zero and below the secp256k1 group order.
def seckey.ok(+k: List<&2, Nat>) -> Bool:
  Bool.and(Nat.is_eq(Tx.len(k), 32n), Bool.and(Bool.not(all_zero(k)), lt.be(k, order())))

def secret(e: Ext) -> Maybe<&2, List<&2, Nat>>:
  match e:
    case Ext{_, _, _, _, _, Private{k}}:
      Some{k}
    case Ext{_, _, _, _, _, Public{_}}:
      None{}

def left(xs: List<&2, Nat>) -> List<&2, Nat>:
  List.take(&2, Nat, xs, 32n)

def chain(xs: List<&2, Nat>) -> List<&2, Nat>:
  List.drop(&2, Nat, xs, 32n)

def child.valid(+i: Nat, +depth: Nat) -> Bool:
  Nat.is_lt(i, 2147483648n) && Nat.is_lt(depth, 255n)

def child.number(hard: Bool, +i: Nat) -> Nat:
  match hard:
    case True{}:
      Nat.add(i, 2147483648n)
    case False{}:
      i

def child.message(hard: Bool, secret: List<&2, Nat>, pub: List<&2, Nat>, +index: Nat) -> List<&2, Nat>:
  match hard:
    case True{}:
      Con{0n, Tx.cat(secret, be4(index))}
    case False{}:
      Tx.cat(pub, be4(index))

def child(+v: Nat, +depth: Nat, +index: Nat, private: Bool, fp: List<&2, Nat>, digest: List<&2, Nat>, +key: List<&2, Nat>) -> Ext:
  Ext{v, 1n+depth, List.take(&2, Nat, fp, 4n), index, chain(digest), Bool.pick(Key, private, Private{key}, Public{key})}

# The xprv or tprv version for a network.
def prv.version(n: Addr.Network) -> Nat:
  match n:
    case Addr.Main{}:
      76066276n
    case _:
      70615956n

# The xpub or tpub version for a network.
def pub.version(n: Addr.Network) -> Nat:
  match n:
    case Addr.Main{}:
      76067358n
    case _:
      70617039n

# The public version that matches a private one: xprv to xpub, tprv to tpub.
def pub.of(+v: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(v, 76066276n), 76067358n, Bool.pick(Nat, Nat.is_eq(v, 70615956n), 70617039n, v))
