import Base
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P

def matches(saved: Tx.Tx, actual: Tx.Tx) -> Bool:
  P.same(Tx.serialize.legacy(saved), Tx.serialize.legacy(actual))

def Octets() -> Data:
  List<&2, Nat>

# witness is the multisig witness script, or empty. cosigners holds the other keys with their origins.
type Key is Data:
  OriginKey{tap: Bool, compressed: Octets, origin: Octets, script: Octets, witness: Octets, cosigners: List<&2, P.Entry>}

type Funding is Data:
  Funding{point: Tx.OutPoint, parent: Tx.Tx, output: Tx.TxOut, key: Key}

type Change is Data:
  Exact{}
  Reserved{amount: Tx.Sats, key: Key}

def script(key: Key) -> Octets:
  OriginKey{_, _, _, bytes, _, _} = key
  bytes

def append_change(change: Change, outputs: List<&2, Tx.TxOut>) -> List<&2, Tx.TxOut>:
  match change:
    case Exact{}:
      outputs
    case Reserved{amount, key}:
      List.append(&2, Tx.TxOut, outputs, [Tx.TxOut{amount, script(key)}])

def inputs(xs: List<&2, Funding>) -> List<&2, Tx.TxIn>:
  match xs:
    case Nil{}:
      []
    case Con{Funding{point, _, _, _}, tail}:
      Tx.TxIn{point, [], 4294967293n, []} <> inputs(tail)

def transaction(funding: List<&2, Funding>, outputs: List<&2, Tx.TxOut>, change: Change) -> Tx.Tx:
  Tx.Tx{2n, inputs(funding), append_change(change, outputs), 0n}

def others(cs: List<&2, P.Entry>, +kind: Nat) -> List<&2, P.Entry>:
  match cs:
    case Nil{}:
      []
    case Con{P.Entry{pub, origin}, rest}:
      P.Entry{kind <> pub, origin} <> others(rest, kind)

def scripted(witness: Octets, kind: Nat) -> List<&2, P.Entry>:
  match witness:
    case Nil{}:
      []
    case Con{b, rest}:
      [P.Entry{[kind], b <> rest}]

def derivation(key: Key, +input: Bool) -> List<&2, P.Entry>:
  match key:
    case OriginKey{False{}, pub, origin, _, witness, cosigners}:
      +kind = Bool.pick(Nat, input, 6n, 2n)
      P.Entry{kind <> pub, origin} <> List.append(&2, P.Entry, others(cosigners, kind), scripted(witness, Bool.pick(Nat, input, 5n, 1n)))
    case OriginKey{True{}, pub, origin, _, _, _}:
      +x = List.drop(&2, Nat, pub, 1n)
      [P.Entry{[Bool.pick(Nat, input, 23n, 5n)], x}, P.Entry{Bool.pick(Nat, input, 22n, 7n) <> x, 0n <> origin}]

def maps(xs: List<&2, Funding>) -> List<&2, List<&2, P.Entry>>:
  match xs:
    case Nil{}:
      []
    case Con{Funding{_, parent, out, key}, tail}:
      (P.Entry{[0n], Tx.serialize(parent)} <> P.Entry{[1n], Tx.txout(out)} <> derivation(key, True{})) <> maps(tail)

def metadata(outputs: List<&2, Tx.TxOut>, change: Change) -> List<&2, List<&2, P.Entry>>:
  match outputs change:
    case Nil{} Exact{}:
      []
    case Nil{} Reserved{_, key}:
      [derivation(key, False{})]
    case Con{_, tail} _:
      Nil{} <> metadata(tail, change)

def build(+funding: List<&2, Funding>, +outputs: List<&2, Tx.TxOut>, +change: Change) -> P.Psbt:
  tx = transaction(funding, outputs, change)
  P.Psbt{[P.Entry{[0n], Tx.serialize.legacy(tx)}], maps(funding), metadata(outputs, change)}
