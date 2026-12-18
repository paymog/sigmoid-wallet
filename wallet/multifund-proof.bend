import Base
import ./multifund.bend as MF
import ./payment.bend as P
import ./select.bend as S
import ./select-proof.bend as Sel
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as Ls
import bend-mathlib@0.8.0.0/bool.bend as B

def Octets() -> Data:
  List<&2, Nat>

# Every signature has at most 73 bytes: a DER signature and the sighash byte.
def short(sigs: List<&2, Octets>) -> Type:
  match sigs:
    case Nil{}:
      Unit
    case Con{s, rest}:
      N.le(Tx.len(s), 73n) & short(rest)

def one(+n: Nat, h: N.lt(n, 253n)) -> {Tx.len(Tx.varint(n)) == 1n : Nat}:
  %Equal.sym(Bool, Nat.is_lt(n, 253n), True{}, h) : {Tx.len(Bool.pick(List<&2, Nat>, _, [n], Bool.pick(List<&2, Nat>, Tx.fits(2n, n), Con{253n, Tx.le(2n, n)}, Con{254n, Tx.le(4n, n)}))) == 1n : Nat}
  {==}

def prefix.case(+small: Bool, +n: Nat, h: {Tx.fits(2n, n) == True{} : Bool}) -> {Tx.len(Bool.pick(List<&2, Nat>, small, [n], Bool.pick(List<&2, Nat>, Tx.fits(2n, n), Con{253n, Tx.le(2n, n)}, Con{254n, Tx.le(4n, n)}))) == Bool.pick(Nat, small, 1n, 3n) : Nat}:
  match small:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Bool, Tx.fits(2n, n), True{}, h) : {Tx.len(Bool.pick(List<&2, Nat>, _, Con{253n, Tx.le(2n, n)}, Con{254n, Tx.le(4n, n)})) == 3n : Nat}
      {==}

# The length prefix of a script shorter than 65536 bytes has the size that the weight uses.
def prefix(+n: Nat, h: {Tx.fits(2n, n) == True{} : Bool}) -> {Tx.len(Tx.varint(n)) == P.compact(n) : Nat}:
  prefix.case(Nat.is_lt(n, 253n), n, h)

def item(+s: Octets, +h: N.le(Tx.len(s), 73n)) -> N.le(Tx.len(Tx.varbytes(s)), 74n):
  %Ls.length_append_sym(&2, Nat, Tx.varint(Tx.len(s)), s) : N.le(_, 74n)
  %Equal.sym(Nat, Tx.len(Tx.varint(Tx.len(s))), 1n, one(Tx.len(s), N.lt_of_le_of_lt(Tx.len(s), 73n, 253n, h, {==}))) : N.le(Nat.add(_, Tx.len(s)), 74n)
  h

def last(+script: Octets, fits: {Tx.fits(2n, Tx.len(script)) == True{} : Bool}) -> N.le(Tx.len(Tx.stack([script])), Nat.add(P.compact(Tx.len(script)), Tx.len(script))):
  %Ls.length_append_sym(&2, Nat, Tx.varbytes(script), []) : N.le(_, Nat.add(P.compact(Tx.len(script)), Tx.len(script)))
  %Equal.sym(Nat, Nat.add(Tx.len(Tx.varbytes(script)), 0n), Tx.len(Tx.varbytes(script)), N.add_zero(Tx.len(Tx.varbytes(script)))) : N.le(_, Nat.add(P.compact(Tx.len(script)), Tx.len(script)))
  %Ls.length_append_sym(&2, Nat, Tx.varint(Tx.len(script)), script) : N.le(_, Nat.add(P.compact(Tx.len(script)), Tx.len(script)))
  %Equal.sym(Nat, Tx.len(Tx.varint(Tx.len(script))), P.compact(Tx.len(script)), prefix(Tx.len(script), fits)) : N.le(Nat.add(_, Tx.len(script)), Nat.add(P.compact(Tx.len(script)), Tx.len(script)))
  N.le_refl(Nat.add(P.compact(Tx.len(script)), Tx.len(script)))

def tail(+sigs: List<&2, Octets>, +script: Octets, short: short(sigs), +fits: {Tx.fits(2n, Tx.len(script)) == True{} : Bool}) ->
  N.le(Tx.len(Tx.stack(List.append(&2, Octets, sigs, [script]))), Nat.add(MF.sigs(List.length(&2, Octets, sigs)), Nat.add(P.compact(Tx.len(script)), Tx.len(script)))):
  match sigs:
    case Nil{}:
      last(script, fits)
    case Con{+s, +rest}:
      (head, more) = short
      +after = Tx.len(Tx.stack(List.append(&2, Octets, rest, [script])))
      +bound = Nat.add(MF.sigs(List.length(&2, Octets, rest)), Nat.add(P.compact(Tx.len(script)), Tx.len(script)))
      %Ls.length_append_sym(&2, Nat, Tx.varbytes(s), Tx.stack(List.append(&2, Octets, rest, [script]))) : N.le(_, Nat.add(Nat.add(74n, MF.sigs(List.length(&2, Octets, rest))), Nat.add(P.compact(Tx.len(script)), Tx.len(script))))
      %N.add_assoc_sym(74n, MF.sigs(List.length(&2, Octets, rest)), Nat.add(P.compact(Tx.len(script)), Tx.len(script))) : N.le(Nat.add(Tx.len(Tx.varbytes(s)), after), _)
      N.add_le_add(Tx.len(Tx.varbytes(s)), after, 74n, bound, item(s, head), tail(rest, script, more, fits))

# The weight bound covers every witness of the supported shape: an empty item, signatures of at
# most 73 bytes, and the script.
law witness_covered:
  for +sigs: List<&2, Octets>
  for +script: Octets
  for short: short(sigs)
  for few: N.lt(List.length(&2, Octets, [] <> List.append(&2, Octets, sigs, [script])), 253n)
  for +fits: {Tx.fits(2n, Tx.len(script)) == True{} : Bool}
  N.le(Tx.len(Tx.witness([] <> List.append(&2, Octets, sigs, [script]))), MF.witness(List.length(&2, Octets, sigs), Tx.len(script)))

def witness_covered(sigs, script, short, few, fits):
  +count = List.length(&2, Octets, [] <> List.append(&2, Octets, sigs, [script]))
  +rest = Tx.stack(List.append(&2, Octets, sigs, [script]))
  +bound = Nat.add(MF.sigs(List.length(&2, Octets, sigs)), Nat.add(P.compact(Tx.len(script)), Tx.len(script)))
  %Equal.sym(Bool, Nat.is_lt(count, 253n), True{}, few) : N.le(Tx.len(Tx.cat(Bool.pick(List<&2, Nat>, _, [count], Bool.pick(List<&2, Nat>, Tx.fits(2n, count), Con{253n, Tx.le(2n, count)}, Con{254n, Tx.le(4n, count)})), Con{0n, rest})), Nat.add(2n, bound))
  N.add_le_add_left(Tx.len(rest), bound, 2n, tail(sigs, script, short, fits))

# A selected multisig plan spends distinct available coins, and its inputs equal the payment, the
# change and the fee. The fee is within the cap.
law multisig_selection:
  for +coins: S.Inputs
  for +outputs: List<&2, Tx.TxOut>
  for +paid: Int.U64
  for +rate: Nat
  for +cap: Int.U64
  for +k: Nat
  for +size: Nat
  Sel.result(MF.select(coins, P.Payment{outputs, paid, rate, cap}, k, size), paid, cap, MF.candidate(coins, P.Payment{outputs, paid, rate, cap}, k, size))

def multisig_selection(coins, outputs, paid, rate, cap, k, size):
  Sel.check(MF.candidate(coins, P.Payment{outputs, paid, rate, cap}, k, size), outputs, paid, rate, cap)
