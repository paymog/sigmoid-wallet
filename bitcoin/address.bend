# Bitcoin networks, scriptPubKeys, and addresses: P2PKH over Base58Check, P2WPKH and P2TR over Bech32 and Bech32m.
import Base
import bend-kit-base58@0.1.0.1/base58.bend as B58
import bend-kit-bech32@0.1.0.2/bech32.bend as B32
import ./tx.bend as Tx

# 2^k - 1. Written this way, pow2(1+j) reduces to pow2(j) + pow2(j).
def pm(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+j:
      +q = pm(j)
      Nat.add(q, Nat.add(1n, q))

def pow2(+k: Nat) -> Nat:
  Nat.add(1n, pm(k))

# The w low bits of x, the most significant first, each 0 or 1.
def bits(+w: Nat, +x: Nat) -> List<&2, Nat>:
  match w:
    case 0n:
      Nil{}
    case 1n+k:
      +p = pow2(k)
      Con{Nat.div(x, p), bits(k, Nat.mod(x, p))}

# The number that bits writes, the most significant bit first.
def value(bs: List<&2, Nat>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{+b, +t}:
      Nat.add(Nat.mul(b, pow2(Tx.len(t))), value(t))

def stream(+w: Nat, xs: List<&2, Nat>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, t}:
      Tx.cat(bits(w, x), stream(w, t))

def zeros(n: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      Con{0n, zeros(k)}

def group.cons(+g: List<&2, Nat>, r: Tx.Got<List<&2, List<&2, Nat>>>) -> Tx.Got<List<&2, List<&2, Nat>>>:
  match r:
    case Tx.Got{+gs, +rest}:
      Tx.Got{Con{g, gs}, rest}

def group.of(m: Maybe<&2, Tx.Got<List<&2, Nat>>>, +bs: List<&2, Nat>, more: List<&2, Nat> -> Tx.Got<List<&2, List<&2, Nat>>>) ->
  Tx.Got<List<&2, List<&2, Nat>>>:
  match m:
    case None{}:
      Tx.Got{Nil{}, bs}
    case Some{Tx.Got{+g, +r}}:
      group.cons(g, more(r))

# Groups of n bits while n bits remain, at most f of them, then the rest.
def groups(+n: Nat, f: Nat, +bs: List<&2, Nat>) -> Tx.Got<List<&2, List<&2, Nat>>>:
  match f:
    case 0n:
      Tx.Got{Nil{}, bs}
    case 1n+g:
      group.of(Tx.rbytes(n, bs), bs, r => groups(n, g, r))

def values(gs: List<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{+g, t}:
      Con{value(g), values(t)}

def got.val(g: Tx.Got<List<&2, List<&2, Nat>>>) -> List<&2, List<&2, Nat>>:
  match g:
    case Tx.Got{+gs, +r}:
      gs

# Octets to 5-bit groups (BIP173): the last group is padded with zero bits.
def to5(xs: List<&2, Nat>) -> List<&2, Nat>:
  +s = Tx.cat(stream(8n, xs), zeros(4n))
  values(got.val(groups(5n, Tx.len(s), s)))

def is_zero(bs: List<&2, Nat>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(Nat.is_eq(b, 0n), is_zero(t))

def below(+n: Nat, xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, t}:
      Bool.and(Nat.is_lt(x, n), below(n, t))

def from5.rest(g: Tx.Got<List<&2, List<&2, Nat>>>) -> Maybe<&2, List<&2, Nat>>:
  match g:
    case Tx.Got{+gs, +r}:
      Bool.pick(Maybe<&2, List<&2, Nat>>, Bool.and(Nat.is_lt(Tx.len(r), 5n), is_zero(r)), Some{values(gs)}, None{})

def from5.ok(ok: Bool, +s: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match ok:
    case True{}:
      from5.rest(groups(8n, Tx.len(s), s))
    case False{}:
      None{}

# 5-bit groups back to octets. Refuses a group of 32 or more, and padding of five bits or more or with a set bit.
def from5(+ds: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  from5.ok(below(32n, ds), stream(5n, ds))

type Network is Data:
  Main{}
  Test{}
  Signet{}
  Regtest{}

# The Bech32 human-readable part. Testnet and signet share it.
def hrp(n: Network) -> String:
  match n:
    case Main{}:
      "bc"
    case Test{}:
      "tb"
    case Signet{}:
      "tb"
    case Regtest{}:
      "bcrt"

# The Base58Check version octet of a P2PKH address. Testnet, signet, and regtest share it.
def p2pkh.prefix(n: Network) -> Nat:
  match n:
    case Main{}:
      0n
    case _:
      111n

# The Base58Check version octet of a WIF private key.
def wif.prefix(n: Network) -> Nat:
  match n:
    case Main{}:
      128n
    case _:
      239n

# A scriptPubKey of a supported type: a 20-octet key hash, or a 32-octet x-only Taproot output key.
type Script is Data:
  P2PKH{hash: List<&2, Nat>}
  P2WPKH{hash: List<&2, Nat>}
  P2TR{key: List<&2, Nat>}

def script(s: Script) -> List<&2, Nat>:
  match s:
    case P2PKH{+h}:
      Tx.cat([118n, 169n, 20n], Tx.cat(h, [136n, 172n]))
    case P2WPKH{+h}:
      Con{0n, Con{20n, h}}
    case P2TR{+k}:
      Con{81n, Con{32n, k}}

def same(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{+x, +s} Con{+y, +t}:
      Bool.and(Nat.is_eq(x, y), same(s, t))
    case _ _:
      False{}

def p2pkh.of(m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, Script>:
  match m:
    case Some{Tx.Got{+h, +r}}:
      Bool.pick(Maybe<&2, Script>, same(r, [136n, 172n]), Some{P2PKH{h}}, None{})
    case _:
      None{}

def exact.of(m: Maybe<&2, Tx.Got<List<&2, Nat>>>) -> Maybe<&2, List<&2, Nat>>:
  match m:
    case Some{Tx.Got{+h, Nil{}}}:
      Some{h}
    case _:
      None{}

def wrap(+which: Nat, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Script>:
  match m:
    case None{}:
      None{}
    case Some{+h}:
      Bool.pick(Maybe<&2, Script>, Nat.is_eq(which, 0n), Some{P2WPKH{h}}, Some{P2TR{h}})

def script.payload(legacy: Bool, witness: Bool, taproot: Bool, rest: List<&2, Nat>) -> Maybe<&2, Script>:
  match legacy witness taproot:
    case True{} _ _:
      match rest:
        case size <> t:
          Bool.pick(Unit -> Maybe<&2, Script>, Nat.is_eq(size, 20n), _ => p2pkh.of(Tx.rbytes(20n, t)), _ => None{})(Unit{})
        case _: None{}
    case _ True{} _: wrap(0n, exact.of(Tx.rbytes(20n, rest)))
    case _ _ True{}: wrap(1n, exact.of(Tx.rbytes(32n, rest)))
    case _ _ _: None{}

# The type of a scriptPubKey, or None for any other script.
def script.of(bs: List<&2, Nat>) -> Maybe<&2, Script>:
  match bs:
    case +op <> +arg <> rest:
      script.payload(Nat.is_eq(op, 118n) && Nat.is_eq(arg, 169n),
        Nat.is_eq(op, 0n) && Nat.is_eq(arg, 20n), Nat.is_eq(op, 81n) && Nat.is_eq(arg, 32n), rest)
    case _: None{}

# A witness version and program (BIP141).
type Witness is Data:
  Witness{version: Nat, program: List<&2, Nat>}

# Version 0 uses Bech32 and versions 1 to 16 use Bech32m (BIP350).
def variant(+ver: Nat) -> B32.Variant:
  Bool.pick(B32.Variant, Nat.is_eq(ver, 0n), B32.Bech32{}, B32.Bech32m{})

def variant.ok(v: B32.Variant, +ver: Nat) -> Bool:
  match v:
    case B32.Bech32{}:
      Nat.is_eq(ver, 0n)
    case B32.Bech32m{}:
      Bool.not(Nat.is_eq(ver, 0n))

# Version 0 to 16; a program of 2 to 40 octets, and 20 or 32 for version 0.
def witness.ok(+ver: Nat, +prog: List<&2, Nat>) -> Bool:
  +n = Tx.len(prog)
  Bool.and(Nat.is_le(ver, 16n), Bool.and(Bool.and(Nat.is_le(2n, n), Nat.is_le(n, 40n)),
    Bool.or(Bool.not(Nat.is_eq(ver, 0n)), Bool.or(Nat.is_eq(n, 20n), Nat.is_eq(n, 32n)))))

# The scriptPubKey of a witness program: OP_0 or OP_1..OP_16, then the program as one push.
def segwit.script(+ver: Nat, +prog: List<&2, Nat>) -> List<&2, Nat>:
  Con{Bool.pick(Nat, Nat.is_eq(ver, 0n), 0n, Nat.add(80n, ver)), Con{Tx.len(prog), prog}}

# The SegWit address of a witness version and program on network n.
def segwit.encode(+n: Network, +ver: Nat, +prog: List<&2, Nat>) -> String:
  B32.encode(variant(ver), hrp(n), Con{ver, to5(prog)})

def segwit.prog(v: B32.Variant, +ver: Nat, m: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Witness>:
  match m:
    case None{}:
      None{}
    case Some{+prog}:
      Bool.pick(Maybe<&2, Witness>, Bool.and(variant.ok(v, ver), witness.ok(ver, prog)), Some{Witness{ver, prog}}, None{})

def segwit.data(v: B32.Variant, data: List<&2, Nat>) -> Maybe<&2, Witness>:
  match data:
    case Nil{}:
      None{}
    case Con{+ver, +d}:
      segwit.prog(v, ver, from5(d))

def segwit.of(+h: String, m: Maybe<&2, B32.Parsed>) -> Maybe<&2, Witness>:
  match m:
    case None{}:
      None{}
    case Some{B32.Parsed{+v, +h2, +data}}:
      Bool.pick(Maybe<&2, Witness>, String.eq(h2, h), segwit.data(v, data), None{})

# The witness version and program of a SegWit address on network n, in either case, or None.
def segwit.decode(+n: Network, +s: String) -> Maybe<&2, Witness>:
  segwit.of(hrp(n), B32.decode(s))

# A Base58Check payload and its four checksum octets, which hash256 must match.
type Check is Data:
  Check{payload: List<&2, Nat>, checksum: List<&2, Nat>}

def check.encode(+payload: List<&2, Nat>, +c: List<&2, Nat>) -> String:
  B58.encode(B58.chars(Tx.cat(payload, c)))

def check.cut(+xs: List<&2, Nat>, ok: Bool) -> Maybe<&2, Check>:
  match ok:
    case True{}:
      +k = Nat.sub(Tx.len(xs), 4n)
      Some{Check{List.take(&2, Nat, xs, k), List.drop(&2, Nat, xs, k)}}
    case False{}:
      None{}

def check.of(m: Maybe<&2, String>) -> Maybe<&2, Check>:
  match m:
    case None{}:
      None{}
    case Some{+str}:
      +xs = B58.octets(str)
      check.cut(xs, Nat.is_le(4n, Tx.len(xs)))

# The payload and checksum of a Base58Check string. The caller checks the checksum.
def check.split(+s: String) -> Maybe<&2, Check>:
  check.of(B58.decode(s))

def p2pkh.encode(+n: Network, +h: List<&2, Nat>, +c: List<&2, Nat>) -> String:
  check.encode(Con{p2pkh.prefix(n), h}, c)

def p2pkh.check(+n: Network, m: Maybe<&2, Check>) -> Maybe<&2, Check>:
  match m:
    case Some{Check{Con{+p, +h}, +c}}:
      Bool.pick(Maybe<&2, Check>, Bool.and(Nat.is_eq(p, p2pkh.prefix(n)), Nat.is_eq(Tx.len(h), 20n)), Some{Check{h, c}}, None{})
    case _:
      None{}

# The key hash and checksum of a P2PKH address on network n. The caller checks the checksum.
def p2pkh.decode(+n: Network, +s: String) -> Maybe<&2, Check>:
  p2pkh.check(n, check.split(s))
