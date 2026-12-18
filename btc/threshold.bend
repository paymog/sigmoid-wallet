import Base
import ./intent.bend as Intent
import ../bitcoin/psbt.bend as P
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/tx.bend as Tx

def Octets() -> Data:
  List<&2, Nat>

type Position is Data:
  Position{branch: Nat, index: Nat}

def leaf(path: List<&2, Nat>) -> Maybe<&2, Position>:
  match path:
    case Con{+branch, Con{+index, Nil{}}}:
      Bool.pick(Maybe<&2, Position>, Bool.and(Nat.is_le(branch, 1n), Nat.is_lt(index, 2147483648n)), Some{Position{branch, index}}, None{})
    case _:
      None{}

# The branch and index of a key path below the enrolled account origin.
def position(account: List<&2, Nat>, path: List<&2, Nat>) -> Maybe<&2, Position>:
  match account:
    case Nil{}:
      leaf(path)
    case Con{+a, rest}:
      match path:
        case Nil{}:
          None{}
        case Con{+b, tail}:
          Bool.pick(Maybe<&2, Position>, Nat.is_eq(a, b), position(rest, tail), None{})

type Found is Data:
  Absent{}
  Invalid{}
  Mine{pub: Octets, at: Position}

# A second claim or a path outside the account is refused.
def claim(found: Found, pub: Octets, at: Maybe<&2, Position>) -> Found:
  match found at:
    case Absent{} Some{p}:
      Mine{pub, p}
    case _ _:
      Invalid{}

# The key that the map assigns to this signer, by master fingerprint.
def mine(ds: List<&2, P.Derivation>, +fp: Octets, +account: List<&2, Nat>, +found: Found) -> Found:
  match ds:
    case Nil{}:
      found
    case Con{P.Derivation{pub, P.Origin{f, path}}, rest}:
      mine(rest, fp, account, Bool.pick(Found, P.same(f, fp), claim(found, pub, position(account, path)), found))

def script_of(out: Tx.TxOut) -> Octets:
  Tx.TxOut{_, raw} = out
  raw

def enrolled(witness: Maybe<&2, Octets>, expected: Octets) -> Bool:
  match witness:
    case None{}:
      False{}
    case Some{w}:
      P.same(w, expected)

def all(t: Maybe<&2, Nat>) -> Bool:
  match t:
    case None{}:
      True{}
    case Some{+n}:
      Nat.is_eq(n, 1n)

# No signature of this key yet, and no finalized script or witness.
def unsigned(+m: List<&2, P.Entry>, pub: Octets) -> Bool:
  Bool.and(Bool.not(P.has(m, 2n <> pub)), Bool.and(Bool.not(P.has(m, [7n])), Bool.not(P.has(m, [8n]))))

# spk and witness come from the enrolled cosigner keys at the claimed branch and index.
def admit(+m: List<&2, P.Entry>, prev: Tx.TxOut, spk: Octets, witness: Octets, pub: Octets) -> Bool:
  Bool.and(enrolled(P.get(m, [5n]), witness), Bool.and(P.same(script_of(prev), spk), Bool.and(unsigned(m, pub), all(P.in.sighash_type(m)))))

def listed(+pub: Octets, keys: List<&2, Octets>) -> Bool:
  match keys:
    case Nil{}:
      False{}
    case Con{key, rest}:
      Bool.or(P.same(pub, key), listed(pub, rest))

def returns(out: Tx.TxOut, spk: Octets) -> Bool:
  P.same(script_of(out), spk)

def signed(s: Maybe<&2, Intent.Spend>, witness: Octets) -> Maybe<&2, List<&2, Sig.Piece>>:
  match s:
    case None{}:
      None{}
    case Some{Intent.Spend{Intent.Plan{tx, _}, i, Tx.TxOut{value, _}}}:
      Sig.bip143(tx, i, witness, value, 1n)

# The BIP143 message for a P2WSH input. Its script code is the witness script.
def message(+plan: Intent.Plan, +i: Nat, witness: Octets) -> Maybe<&2, List<&2, Sig.Piece>>:
  signed(Intent.input(plan, i), witness)
