import Base
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx

def Octets() -> Data:
  List<&2, Nat>

def numbers(steps: List<&2, Bip.Step>) -> List<&2, Nat>:
  match steps:
    case Nil{}:
      []
    case Con{Bip.Step{index, hard}, rest}:
      Bip.child.number(hard, index) <> numbers(rest)

def decode(numbers: List<&2, Nat>) -> List<&2, Bip.Step>:
  match numbers:
    case Nil{}:
      []
    case Con{+n, rest}:
      +hard = Nat.is_le(2147483648n, n)
      Bip.Step{Bool.pick(Nat, hard, Nat.sub(n, 2147483648n), n), hard} <> decode(rest)

def steps(xs: List<&2, Bip.Step>) -> Octets:
  match xs:
    case Nil{}:
      []
    case Con{Bip.Step{n, hard}, rest}:
      Tx.cat(Tx.le(4n, Bip.child.number(hard, n)), steps(rest))

def encode(fp: Octets, base: List<&2, Bip.Step>, branch: Nat, index: Nat) -> Octets:
  Tx.cat(fp, Tx.cat(steps(base), Tx.cat(Tx.le(4n, branch), Tx.le(4n, index))))

def keys(entries: List<&2, P.Entry>) -> List<&2, Octets>:
  match entries:
    case Nil{}:
      []
    case Con{P.Entry{key, _}, rest}:
      key <> keys(rest)
