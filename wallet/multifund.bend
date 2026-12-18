import Base
import ./payment.bend as P
import ./select.bend as S
import ./ledger.bend as L
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

# Each signature is at most 73 bytes and has a one-byte length.
def sigs(count: Nat) -> Nat:
  match count:
    case 0n:
      0n
    case 1n+j:
      Nat.add(74n, sigs(j))

# The item count, the empty item, k signatures, and the script with its length prefix.
def witness(k: Nat, +size: Nat) -> Nat:
  Nat.add(2n, Nat.add(sigs(k), Nat.add(P.compact(size), size)))

# The bound holds for fewer than 253 stack items and a script shorter than 65536 bytes.
def supported(k: Nat, +size: Nat) -> Bool:
  Bool.and(Nat.is_lt(Nat.add(2n, k), 253n), Tx.fits(2n, size))

# count inputs, each with 41 stripped bytes and a k-signature witness for a script of size bytes.
def weight(+count: Nat, k: Nat, size: Nat, +outputs: List<&2, Tx.TxOut>) -> Nat:
  base = Nat.add(8n, Nat.add(P.compact(count), P.compact(List.length(&2, Tx.TxOut, outputs))))
  stripped = Nat.mul(4n, Nat.add(base, Nat.add(Nat.mul(41n, count), P.output_size(outputs))))
  Nat.add(2n, Nat.add(stripped, Nat.mul(count, witness(k, size))))

def step(sum: Maybe<&2, Int.U64>, +payment: P.Payment, +selected: S.Inputs, +count: Nat, +k: Nat, +size: Nat, next: Int.U64 -> Maybe<&2, S.Plan>) -> Maybe<&2, S.Plan>:
  match sum:
    case None{}:
      None{}
    case Some{+n}:
      S.choose(S.priced(payment, selected, n, weight(count, k, size, S.outputs(payment)), True{}), u => next(n))

def search(xs: S.Inputs, +payment: P.Payment, +selected: S.Inputs, +sum: Int.U64, +count: Nat, +k: Nat, +size: Nat) -> Maybe<&2, S.Plan>:
  match xs:
    case Nil{}:
      None{}
    case Con{S.Input{_, _, _, False{}}, tail}:
      search(tail, payment, selected, sum, count, k, size)
    case Con{S.Input{+key, +value, +tr, True{}}, tail}:
      +more : S.Inputs = S.Input{key, value, tr, True{}} <> selected
      step(L.add(sum, value), payment, more, 1n+count, k, size, n => search(tail, payment, more, n, 1n+count, k, size))

def candidate(xs: S.Inputs, payment: P.Payment, k: Nat, size: Nat) -> Maybe<&2, S.Plan>:
  search(xs, payment, [], Int.U64.from_u32(0), 0n, k, size)

def select(xs: S.Inputs, +payment: P.Payment, k: Nat, size: Nat) -> Maybe<&2, S.Plan>:
  S.verify(candidate(xs, payment, k, size), payment)
