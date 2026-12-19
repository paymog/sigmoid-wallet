import Base
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P

def Octets() -> Data:
  List<&2, Nat>

# The last two steps of an owned key path: an unhardened branch and index.
def leaf(rest: List<&2, Nat>, change: Bool) -> Bool:
  match rest:
    case [+branch, index]:
      Bool.and(Bool.pick(Bool, change, Nat.is_eq(branch, 1n), Nat.is_lt(branch, 2n)), Nat.is_lt(index, 2147483648n))
    case _:
      False{}

def under(account: List<&2, Nat>, path: List<&2, Nat>, change: Bool) -> Bool:
  match account:
    case Nil{}:
      leaf(path, change)
    case Con{+a, rest}:
      match path:
        case Nil{}:
          False{}
        case Con{+b, tail}:
          Bool.and(Nat.is_eq(a, b), under(rest, tail, change))

def owned(+fp: Octets, +account: List<&2, Nat>, change: Bool, o: Maybe<&2, P.Origin>) -> Bool:
  match o:
    case None{}:
      False{}
    case Some{P.Origin{fingerprint, path}}:
      Bool.and(P.same(fp, fingerprint), under(account, path, change))

# The one key origin of a map. A second key or a script path gives None.
def single(plain: List<&2, P.Derivation>, tap: List<&2, P.TapDerivation>) -> Maybe<&2, P.Origin>:
  match plain tap:
    case Con{P.Derivation{_, o}, Nil{}} Nil{}:
      Some{o}
    case Nil{} Con{P.TapDerivation{_, Nil{}, o}, Nil{}}:
      Some{o}
    case _ _:
      None{}

def same_out(a: Tx.TxOut, b: Tx.TxOut) -> Bool:
  match a b:
    case Tx.TxOut{Tx.Sats{+h1, +l1}, +s1} Tx.TxOut{Tx.Sats{+h2, +l2}, +s2}:
      Bool.and(Nat.is_eq(h1, h2), Bool.and(Nat.is_eq(l1, l2), P.same(s1, s2)))

def spends(m: Maybe<&2, Tx.TxOut>, o: Tx.TxOut) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      same_out(x, o)

# id is the computed ID of parent. The spent output of parent must equal the witness UTXO.
def evidence(parent: Maybe<&2, Tx.Tx>, out: Maybe<&2, Tx.TxOut>, hash: Octets, vout: Nat, id: Octets) -> Bool:
  match parent out:
    case Some{Tx.Tx{_, _, outs, _}} Some{o}:
      Bool.and(P.same(id, hash), spends(P.nth(Tx.TxOut, outs, vout), o))
    case _ _:
      False{}

def input_ok(input: Tx.TxIn, +fp: Octets, +account: List<&2, Nat>, +m: List<&2, P.Entry>, id: Octets) -> Bool:
  match input:
    case Tx.TxIn{Tx.OutPoint{hash, vout}, _, _, _}:
      Bool.and(evidence(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id), owned(fp, account, False{}, single(P.in.bip32_derivations(m), P.in.tap_bip32_derivations(m))))

def inputs_ok(ins: List<&2, Tx.TxIn>, maps: List<&2, List<&2, P.Entry>>, ids: List<&2, Octets>, +fp: Octets, +account: List<&2, Nat>) -> Bool:
  match ins maps ids:
    case Nil{} Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{+m, ms} Con{id, rest}:
      Bool.and(input_ok(x, fp, account, m, id), inputs_ok(xs, ms, rest, fp, account))
    case _ _ _:
      False{}

def claims(plain: List<&2, P.Derivation>, tap: List<&2, P.TapDerivation>) -> Bool:
  match plain tap:
    case Nil{} Nil{}:
      False{}
    case _ _:
      True{}

def change(+fp: Octets, +account: List<&2, Nat>, +m: List<&2, P.Entry>) -> Bool:
  owned(fp, account, True{}, single(P.out.bip32_derivations(m), P.out.tap_bip32_derivations(m)))

# An output with a key origin must be change of the account.
def outputs_ok(maps: List<&2, List<&2, P.Entry>>, +fp: Octets, +account: List<&2, Nat>) -> Bool:
  match maps:
    case Nil{}:
      True{}
    case Con{+m, rest}:
      Bool.and(Bool.or(Bool.not(claims(P.out.bip32_derivations(m), P.out.tap_bip32_derivations(m))), change(fp, account, m)), outputs_ok(rest, fp, account))

type Spot is Data:
  Spot{branch: Nat, index: Nat}

def spot(path: List<&2, Nat>) -> Maybe<&2, Spot>:
  match path:
    case Nil{}:
      None{}
    case Con{_, Nil{}}:
      None{}
    case Con{branch, Con{index, Nil{}}}:
      Some{Spot{branch, index}}
    case Con{_, Con{b, Con{c, rest}}}:
      spot(b <> c <> rest)

# The branch and index that the first key origin of a map claims.
def first(ds: List<&2, P.Derivation>) -> Maybe<&2, Spot>:
  match ds:
    case Nil{}:
      None{}
    case Con{P.Derivation{_, P.Origin{_, path}}, _}:
      spot(path)

def holds(found: Maybe<&2, Octets>, value: Octets) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{x}:
      P.same(x, value)

# The map holds every expected entry with the expected value.
def carries(+m: List<&2, P.Entry>, expected: List<&2, P.Entry>) -> Bool:
  match expected:
    case Nil{}:
      True{}
    case Con{P.Entry{key, value}, rest}:
      Bool.and(holds(P.get(m, key), value), carries(m, rest))

def pays(out: Maybe<&2, Tx.TxOut>, script: Octets) -> Bool:
  match out:
    case None{}:
      False{}
    case Some{Tx.TxOut{_, raw}}:
      P.same(raw, script)

# expected holds the key origin of each cosigner and the witness script. The map names no other key.
def cosigned_input(input: Tx.TxIn, +m: List<&2, P.Entry>, id: Octets, expected: List<&2, P.Entry>, keys: Nat, script: Octets) -> Bool:
  match input:
    case Tx.TxIn{Tx.OutPoint{hash, vout}, _, _, _}:
      Bool.and(evidence(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id), Bool.and(carries(m, expected), Bool.and(Nat.is_eq(List.length(&2, P.Derivation, P.in.bip32_derivations(m)), keys), Bool.and(Bool.not(claims([], P.in.tap_bip32_derivations(m))), pays(P.in.witness_utxo(m), script)))))

def cosigned_output(+m: List<&2, P.Entry>, expected: List<&2, P.Entry>, keys: Nat, out: Tx.TxOut, script: Octets) -> Bool:
  Bool.and(carries(m, expected), Bool.and(Nat.is_eq(List.length(&2, P.Derivation, P.out.bip32_derivations(m)), keys), Bool.and(Bool.not(claims([], P.out.tap_bip32_derivations(m))), pays(Some{out}, script))))

def ready(tx: Tx.Tx, ins: List<&2, List<&2, P.Entry>>, outs: List<&2, List<&2, P.Entry>>, ids: List<&2, Octets>, +fp: Octets, +account: List<&2, Nat>) -> Bool:
  Bool.and(inputs_ok(Tx.inputs(tx), ins, ids, fp, account), outputs_ok(outs, fp, account))
