import Base
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import ../btc/path.bend as Path
import ./origin.bend as Origin

def Octets() -> Data:
  List<&2, Nat>

type Cosigner is Data:
  Cosigner{fingerprint: String, path: String, xpub: String}

type Parsed is Data:
  Parsed{threshold: Nat, cosigners: List<&2, Cosigner>}

# Standard P2WSH scripts hold at most 15 keys.
def threshold(+k: Nat, +n: Nat) -> Bool:
  Bool.and(Nat.is_le(1n, k), Bool.and(Nat.is_le(k, n), Bool.and(Nat.is_le(2n, n), Nat.is_le(n, 15n))))

def absent(+x: Octets, ys: List<&2, Octets>) -> Bool:
  match ys:
    case Nil{}:
      True{}
    case Con{y, rest}:
      Bool.and(Bool.not(P.same(x, y)), absent(x, rest))

def distinct(keys: List<&2, Octets>) -> Bool:
  match keys:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      Bool.and(absent(x, rest), distinct(rest))

def policy(+k: Nat, +keys: List<&2, Octets>) -> Bool:
  Bool.and(threshold(k, List.length(&2, Octets, keys)), distinct(keys))

# m/48'/coin'/account'/2' is the BIP48 origin of a P2WSH cosigner key.
def origin(steps: List<&2, Bip.Step>, +child: Nat, +coin: Nat) -> Bool:
  match steps:
    case Con{Bip.Step{48n, True{}}, Con{Bip.Step{c, True{}}, Con{Bip.Step{_, True{}}, Con{Bip.Step{2n, True{}}, Nil{}}}}}:
      Bool.and(Nat.is_eq(c, coin), Nat.is_eq(child, Bip.child.number(True{}, 2n)))
    case _:
      False{}

def cosigner_ok(key: Maybe<&2, Bip.Ext>, steps: List<&2, Bip.Step>, +net: Addr.Network) -> Bool:
  match key:
    case None{}:
      False{}
    case Some{Bip.Ext{version, depth, _, child, _, k}}:
      Bool.and(Origin.is_public(k), Bool.and(Nat.is_eq(version, Bip.pub.version(net)), Bool.and(Nat.is_eq(depth, 4n), origin(steps, child, Path.coin_type(net)))))

def insert(+x: Octets, ys: List<&2, Octets>) -> List<&2, Octets>:
  match ys:
    case Nil{}:
      [x]
    case Con{+y, +rest}:
      Bool.pick(List<&2, Octets>, Bip.lt.be(x, y), x <> y <> rest, y <> insert(x, rest))

def sort(keys: List<&2, Octets>) -> List<&2, Octets>:
  match keys:
    case Nil{}:
      []
    case Con{+x, rest}:
      insert(x, sort(rest))

def pushes(keys: List<&2, Octets>) -> Octets:
  match keys:
    case Nil{}:
      []
    case Con{key, rest}:
      33n <> List.append(&2, Nat, key, pushes(rest))

# OP_k, the keys in ascending order, OP_n, OP_CHECKMULTISIG.
def script(+k: Nat, +keys: List<&2, Octets>) -> Octets:
  Nat.add(80n, k) <> List.append(&2, Nat, pushes(sort(keys)), [Nat.add(80n, List.length(&2, Octets, keys)), 174n])

def keys_text(cs: List<&2, Cosigner>, +branch: String) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{Cosigner{fp, path, xpub}, rest}:
      ",[" ++ fp ++ String.drop(path, 1n) ++ "]" ++ xpub ++ "/" ++ branch ++ "/*" ++ keys_text(rest, branch)

def body(+k: Nat, cs: List<&2, Cosigner>, branch: String) -> String:
  "wsh(sortedmulti(" ++ Nat.show(k) ++ keys_text(cs, branch) ++ "))"

def cosigner.of(fields: List<&2, String>) -> Maybe<&2, Cosigner>:
  match fields:
    case [origin_text, suffix]:
      +source = String.drop(origin_text, 1n)
      Some{Cosigner{String.take(source, 8n), "m" ++ String.drop(source, 8n), String.take(suffix, 111n)}}
    case _:
      None{}

def cosigners.cons(c: Maybe<&2, Cosigner>, rest: Maybe<&2, List<&2, Cosigner>>) -> Maybe<&2, List<&2, Cosigner>>:
  match c rest:
    case Some{x} Some{xs}:
      Some{x <> xs}
    case _ _:
      None{}

def cosigners(parts: List<&2, String>) -> Maybe<&2, List<&2, Cosigner>>:
  match parts:
    case Nil{}:
      Some{[]}
    case Con{part, rest}:
      cosigners.cons(cosigner.of(String.split(part, ']')), cosigners(rest))

def parsed(k: Maybe<&2, Nat>, cs: Maybe<&2, List<&2, Cosigner>>) -> Maybe<&2, Parsed>:
  match k cs:
    case Some{n} Some{xs}:
      Some{Parsed{n, xs}}
    case _ _:
      None{}

def parse.parts(parts: List<&2, String>) -> Maybe<&2, Parsed>:
  match parts:
    case Con{head, rest}:
      parsed(Nat.read(String.drop(head, 16n)), cosigners(rest))
    case Nil{}:
      None{}

# A loose reading. The caller rebuilds the canonical text and compares it with the input.
def parse(text: String) -> Maybe<&2, Parsed>:
  parse.parts(String.split(text, ','))
