import Base
import ./psbt.bend as B
import ./multi.bend as M
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as I

def Octets() -> Data:
  List<&2, Nat>

def last(xs: Octets, d: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      d
    case Con{+x, rest}:
      last(rest, Some{x})

# SIGHASH_ALL commits to every input and output.
def all_flag(m: Maybe<&2, Nat>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+n}:
      Nat.is_eq(n, 1n)

def ecdsa(s: P.PartialSig, +key: Octets) -> Bool:
  match s:
    case P.PartialSig{pk, sig}:
      Bool.and(P.same(key, pk), all_flag(last(sig, None{})))

def all_ecdsa(sigs: List<&2, P.PartialSig>, +key: Octets) -> Bool:
  match sigs:
    case Nil{}:
      True{}
    case Con{s, rest}:
      Bool.and(ecdsa(s, key), all_ecdsa(rest, key))

# The one public key that the saved plan lists for an input.
def key(ds: List<&2, P.Derivation>) -> Maybe<&2, Octets>:
  match ds:
    case Con{P.Derivation{pk, _}, Nil{}}:
      Some{pk}
    case _:
      None{}

def plain(key: Maybe<&2, Octets>, sigs: List<&2, P.PartialSig>) -> Bool:
  match key sigs:
    case Some{+k} Con{s, rest}:
      Bool.and(ecdsa(s, k), all_ecdsa(rest, k))
    case _ _:
      False{}

def listed(+pk: Octets, keys: List<&2, Octets>) -> Bool:
  match keys:
    case Nil{}:
      False{}
    case Con{key, rest}:
      Bool.or(P.same(pk, key), listed(pk, rest))

def listed_all(sigs: List<&2, P.PartialSig>, +allowed: List<&2, Octets>) -> Bool:
  match sigs:
    case Nil{}:
      True{}
    case Con{P.PartialSig{pk, sig}, rest}:
      Bool.and(Bool.and(listed(pk, allowed), all_flag(last(sig, None{}))), listed_all(rest, allowed))

def sig_keys(sigs: List<&2, P.PartialSig>) -> List<&2, Octets>:
  match sigs:
    case Nil{}:
      []
    case Con{P.PartialSig{pk, _}, rest}:
      pk <> sig_keys(rest)

def keys(ds: List<&2, P.Derivation>) -> List<&2, Octets>:
  match ds:
    case Nil{}:
      []
    case Con{P.Derivation{pk, _}, rest}:
      pk <> keys(rest)

# OP_k opens a multisig witness script.
def threshold(script: Octets) -> Nat:
  match script:
    case Nil{}:
      0n
    case Con{op, _}:
      Nat.sub(op, 80n)

# At least k signatures, each under a different key that the saved plan lists for the input.
def quorum(+allowed: List<&2, Octets>, +k: Nat, +sigs: List<&2, P.PartialSig>) -> Bool:
  +signers = sig_keys(sigs)
  Bool.and(Nat.is_le(1n, k), Bool.and(Nat.is_le(k, List.length(&2, Octets, signers)), Bool.and(listed_all(sigs, allowed), M.distinct(signers))))

# A saved input with a witness script is multisig. Any other input has one key.
def keyed(script: Maybe<&2, Octets>, +s: List<&2, P.Entry>, +r: List<&2, P.Entry>) -> Bool:
  match script:
    case None{}:
      plain(key(P.in.bip32_derivations(s)), P.in.partial_sigs(r))
    case Some{w}:
      quorum(keys(P.in.bip32_derivations(s)), threshold(w), P.in.partial_sigs(r))

def schnorr(sig: Maybe<&2, Octets>) -> Bool:
  match sig:
    case None{}:
      False{}
    case Some{+s}:
      Bool.or(Nat.is_eq(Tx.len(s), 64n), Bool.and(Nat.is_eq(Tx.len(s), 65n), all_flag(last(s, None{}))))

def empty(sigs: List<&2, P.PartialSig>) -> Bool:
  match sigs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

def signed(tap: Bool, +s: List<&2, P.Entry>, +r: List<&2, P.Entry>) -> Bool:
  match tap:
    case True{}:
      Bool.and(schnorr(P.in.tap_key_sig(r)), empty(P.in.partial_sigs(r)))
    case False{}:
      Bool.and(keyed(P.get(s, [5n]), s, r), Bool.not(P.is_some(Octets, P.in.tap_key_sig(r))))

def taproot(ds: List<&2, P.TapDerivation>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# s is the saved input map and r is the returned one.
def input(+s: List<&2, P.Entry>, +r: List<&2, P.Entry>) -> Bool:
  +tap = taproot(P.in.tap_bip32_derivations(s))
  Bool.and(P.is_some(I.Mode, I.mode(tap, P.in.sighash_type(r))), signed(tap, s, r))

def inputs(ss: List<&2, List<&2, P.Entry>>, rs: List<&2, List<&2, P.Entry>>) -> Bool:
  match ss rs:
    case Nil{} Nil{}:
      True{}
    case Con{+s, st} Con{+r, rt}:
      Bool.and(input(s, r), inputs(st, rt))
    case _ _:
      False{}

def agree(a: Maybe<&2, Tx.Tx>, b: Maybe<&2, Tx.Tx>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      B.matches(x, y)
    case _ _:
      False{}

def accept(saved: P.Psbt, returned: P.Psbt) -> Bool:
  match saved returned:
    case P.Psbt{+g1, +i1, +o1} P.Psbt{+g2, +i2, +o2}:
      Bool.and(agree(P.tx(P.Psbt{g1, i1, o1}), P.tx(P.Psbt{g2, i2, o2})), inputs(i1, i2))
