import Base
import ./threshold.bend as T
import ./intent.bend as Intent
import ./LAWS.bend as Laws
import ./PROOF.bend as Proofs
import ../wallet/preflight-proof.bend as PF
import ../bitcoin/psbt.bend as P
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/tx.bend as Tx
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def present(p: Maybe<&2, T.Position>) -> Type:
  match p:
    case None{}:
      Empty
    case Some{_}:
      Unit

def missing(-A: Type, +p: T.Position, h: {None{} == Some{p} : Maybe<&2, T.Position>}) -> A:
  Empty.absurd(A, (%Equal.sym(Maybe<&2, T.Position>, None{}, Some{p}, h) : present(_); Unit{}))

def picked(+c: Bool, +v: Maybe<&2, T.Position>, +p: T.Position, h: {Bool.pick(Maybe<&2, T.Position>, c, v, None{}) == Some{p} : Maybe<&2, T.Position>}) -> {c == True{} : Bool} & {v == Some{p} : Maybe<&2, T.Position>}:
  match c:
    case True{}:
      ({==}, h)
    case False{}:
      missing({False{} == True{} : Bool} & {v == Some{p} : Maybe<&2, T.Position>}, p, h)

def suffix(path: T.Octets, branch: Nat, index: Nat) -> Type:
  {path == [branch, index] : T.Octets} & {Nat.is_le(branch, 1n) == True{} : Bool} & {Nat.is_lt(index, 2147483648n) == True{} : Bool}

def leaf_ok(path: T.Octets, p: Maybe<&2, T.Position>) -> Type:
  match p:
    case None{}:
      Empty
    case Some{T.Position{b, i}}:
      suffix(path, b, i)

def checked_leaf(+x: Nat, +y: Nat, +b: Nat, +i: Nat, facts: {Bool.and(Nat.is_le(x, 1n), Nat.is_lt(y, 2147483648n)) == True{} : Bool} & {Some{T.Position{x, y}} == Some{T.Position{b, i}} : Maybe<&2, T.Position>}) -> suffix([x, y], b, i):
  (+ok, eq) = facts
  %eq : leaf_ok([x, y], _)
  ({==}, (B.eq_true_of_and_left(Nat.is_le(x, 1n), Nat.is_lt(y, 2147483648n), ok), B.eq_true_of_and_right(Nat.is_le(x, 1n), Nat.is_lt(y, 2147483648n), ok)))

def leaf_path(+path: T.Octets, +b: Nat, +i: Nat, h: {T.leaf(path) == Some{T.Position{b, i}} : Maybe<&2, T.Position>}) -> suffix(path, b, i):
  match path:
    case Nil{}:
      missing(suffix([], b, i), T.Position{b, i}, h)
    case Con{+x, Nil{}}:
      missing(suffix([x], b, i), T.Position{b, i}, h)
    case Con{+x, Con{+y, Nil{}}}:
      +left = Nat.is_le(x, 1n)
      +right = Nat.is_lt(y, 2147483648n)
      checked_leaf(x, y, b, i, picked(Bool.and(left, right), Some{T.Position{x, y}}, T.Position{b, i}, h))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      missing(suffix(x <> y <> z <> rest, b, i), T.Position{b, i}, h)

def prepend(+a: Nat, +b: Nat, +tail: T.Octets, +end: T.Octets, -A: Type, same: {Nat.is_eq(a, b) == True{} : Bool}, facts: {tail == end : T.Octets} & A) -> {b <> tail == a <> end : T.Octets} & A:
  (eq, bounds) = facts
  %N.eq_of_is_eq(a, b, same) : {_ <> tail == a <> end : T.Octets} & A
  (Equal.cong(T.Octets, T.Octets, xs => a <> xs, tail, end, eq), bounds)

def extend(-A: Type, -C: Type, -D: Type, pair: A & C, f: A -> C -> D) -> D:
  (x, y) = pair
  f(x, y)

law position_path:
  for +account: T.Octets
  for +path: T.Octets
  for +branch: Nat
  for +index: Nat
  for h: {T.position(account, path) == Some{T.Position{branch, index}} : Maybe<&2, T.Position>}
  {path == List.append(&2, Nat, account, [branch, index]) : T.Octets} & {Nat.is_le(branch, 1n) == True{} : Bool} & {Nat.is_lt(index, 2147483648n) == True{} : Bool}

def position_path(account, path, branch, index, h):
  match account:
    case Nil{}:
      leaf_path(path, branch, index, h)
    case Con{+a, +rest}:
      match path:
        case Nil{}:
          missing({[] == a <> List.append(&2, Nat, rest, [branch, index]) : T.Octets} & {Nat.is_le(branch, 1n) == True{} : Bool} & {Nat.is_lt(index, 2147483648n) == True{} : Bool}, T.Position{branch, index}, h)
        case Con{+b, +tail}:
          +end = List.append(&2, Nat, rest, [branch, index])
          -bounds = {Nat.is_le(branch, 1n) == True{} : Bool} & {Nat.is_lt(index, 2147483648n) == True{} : Bool}
          extend({Nat.is_eq(a, b) == True{} : Bool}, {T.position(rest, tail) == Some{T.Position{branch, index}} : Maybe<&2, T.Position>}, {b <> tail == a <> end : T.Octets} & bounds,
            picked(Nat.is_eq(a, b), T.position(rest, tail), T.Position{branch, index}, h),
            same => found => prepend(a, b, tail, end, bounds, same, position_path(rest, tail, branch, index, found)))

def no(-T: Type, h: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, B.false_ne_true()(h))

def clear(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      no({True{} == False{} : Bool}, h)

def enrolled_eq(+witness: Maybe<&2, T.Octets>, +expected: T.Octets, +h: {T.enrolled(witness, expected) == True{} : Bool}) -> {witness == Some{expected} : Maybe<&2, T.Octets>}:
  match witness:
    case None{}:
      no({None{} == Some{expected} : Maybe<&2, T.Octets>}, h)
    case Some{+w}:
      %PF.equal(w, expected, h) : {Some{w} == Some{_} : Maybe<&2, T.Octets>}
      {==}

# A signature is prepared only for an input whose witness script is the enrolled script, whose
# spent output pays the enrolled script hash, and that this key has not signed.
law signs_enrolled:
  for +m: List<&2, P.Entry>
  for +prev: Tx.TxOut
  for +spk: T.Octets
  for +witness: T.Octets
  for +pub: T.Octets
  for +ok: {T.admit(m, prev, spk, witness, pub) == True{} : Bool}
  {P.get(m, [5n]) == Some{witness} : Maybe<&2, T.Octets>} & {T.script_of(prev) == spk : List<&2, Nat>} & {P.has(m, 2n <> pub) == False{} : Bool}

def signs_enrolled(m, prev, spk, witness, pub, ok):
  +a = T.enrolled(P.get(m, [5n]), witness)
  +b = P.same(T.script_of(prev), spk)
  +c = T.unsigned(m, pub)
  +d = T.all(P.in.sighash_type(m))
  +rest = B.eq_true_of_and_right(a, Bool.and(b, Bool.and(c, d)), ok)
  +free = B.eq_true_of_and_left(c, d, B.eq_true_of_and_right(b, Bool.and(c, d), rest))
  +mine = Bool.not(P.has(m, 2n <> pub))
  (enrolled_eq(P.get(m, [5n]), witness, B.eq_true_of_and_left(a, Bool.and(b, Bool.and(c, d)), ok)), (PF.equal(T.script_of(prev), spk, B.eq_true_of_and_left(b, Bool.and(c, d), rest)), clear(P.has(m, 2n <> pub), B.eq_true_of_and_left(mine, Bool.and(Bool.not(P.has(m, [7n])), Bool.not(P.has(m, [8n]))), free))))

def pieces(+v: Nat, +ins: List<&2, Tx.TxIn>, x: Tx.TxIn, outs: List<&2, Nat>, +lock: Nat, witness: T.Octets, prev: Tx.TxOut) -> List<&2, Sig.Piece>:
  Tx.TxIn{Tx.OutPoint{id, n}, _, seq, _} = x
  Tx.TxOut{a, _} = prev
  [Sig.Raw{Tx.le(4n, v)}, Sig.Hashed2{Sig.outpoints(ins)}, Sig.Hashed2{Sig.sequences(ins)},
    Sig.Raw{Tx.cat(id, Tx.le(4n, n))}, Sig.Raw{Tx.varbytes(witness)},
    Sig.Raw{Laws.sat.bytes(a)}, Sig.Raw{Tx.le(4n, seq)}, Sig.Hashed2{outs},
    Sig.Raw{Tx.le(4n, lock)}, Sig.Raw{[1n, 0n, 0n, 0n]}]

# The signed message commits to the witness script, the selected previous amount and every reviewed output.
law script_all:
  for +v: Nat
  for +ins: List<&2, Tx.TxIn>
  for +outs: List<&2, Tx.TxOut>
  for +lock: Nat
  for +prevs: List<&2, Tx.TxOut>
  for +i: Nat
  for +x: Tx.TxIn
  for +out: Tx.TxOut
  for +witness: T.Octets
  for current: {Sig.at(Tx.TxIn, ins, i) == Some{x} : Maybe<&2, Tx.TxIn>}
  for spent: {Sig.at(Tx.TxOut, prevs, i) == Some{out} : Maybe<&2, Tx.TxOut>}
  {T.message(Intent.Plan{Tx.Tx{v, ins, outs, lock}, prevs}, i, witness) == Some{pieces(v, ins, x, Laws.outputs.bytes(outs), lock, witness, out)} : Maybe<&2, List<&2, Sig.Piece>>}

def script_all(v, ins, outs, lock, prevs, i, x, out, witness, current, spent):
  match x out:
    case Tx.TxIn{Tx.OutPoint{+id, +n}, +ss, +seq, +ws} Tx.TxOut{Tx.Sats{+hi, +lo}, +sc}:
      +p = {Tx.TxIn{Tx.OutPoint{id, n}, ss, seq, ws} : Tx.TxIn}
      +a = {Tx.Sats{hi, lo} : Tx.Sats}
      +plan = {Intent.Plan{Tx.Tx{v, ins, outs, lock}, prevs} : Intent.Plan}
      %Equal.sym(Maybe<&2, Tx.TxOut>, Sig.at(Tx.TxOut, prevs, i), Some{Tx.TxOut{a, sc}}, spent) :
        {T.signed(Intent.selected(_, plan, i), witness) == Some{pieces(v, ins, p, Laws.outputs.bytes(outs), lock, witness, Tx.TxOut{a, sc})} : Maybe<&2, List<&2, Sig.Piece>>}
      %Equal.sym(Maybe<&2, Tx.TxIn>, Sig.at(Tx.TxIn, ins, i), Some{p}, current) :
        {Sig.bip143.go(_, Some{Sig.Hashed2{Tx.outs(outs)}}, False{}, 1n, v, ins, lock, witness, a, 1n) == Some{pieces(v, ins, p, Laws.outputs.bytes(outs), lock, witness, Tx.TxOut{a, sc})} : Maybe<&2, List<&2, Sig.Piece>>}
      %Proofs.outputs(outs) : {Some{pieces(v, ins, p, Tx.outs(outs), lock, witness, Tx.TxOut{a, sc})} == Some{pieces(v, ins, p, _, lock, witness, Tx.TxOut{a, sc})} : Maybe<&2, List<&2, Sig.Piece>>}
      {==}
