import Base
import ./policy.bend as P
import ./points-sort-proof.bend as Sort
import ./txid-proof.bend as T
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as PSBT
import ../bitcoin/PROOF.bend as Bitcoin
import ../spend/ledger.bend as L
import ../spend/independent-proof.bend as I
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Inputs() -> Data:
  List<&2, Tx.TxIn>

def valid(xs: Inputs) -> Data:
  match xs:
    case Nil{}: Unit
    case Tx.TxIn{Tx.OutPoint{h, i}, _, _, _} <> t: T.both(T.valid(h, i), valid(t))

def member(xs: Inputs, +s: String) -> Bool:
  match xs:
    case Nil{}: False{}
    case Tx.TxIn{Tx.OutPoint{h, i}, _, _, _} <> t: String.eq(P.text(h, i), s) || member(t, s)

def mapped(+xs: Inputs, +s: String) -> {L.has(P.outpoints(xs), s) == member(xs, s) : Bool}:
  match xs:
    case Nil{}: {==}
    case Tx.TxIn{Tx.OutPoint{+h, +i}, _, _, _} <> +t:
      Equal.cong(Bool, Bool, b => String.eq(P.text(h, i), s) || b, L.has(P.outpoints(t), s), member(t, s), mapped(t, s))

law recorded_inputs:
  for +xs: Inputs
  for +s: String
  {L.has(P.points(xs), s) == member(xs, s) : Bool}

def recorded_inputs(xs, s):
  Equal.trans(Bool, L.has(P.points(xs), s), L.has(P.outpoints(xs), s), member(xs, s), Sort.preserved(P.outpoints(xs), Sort.Member{s}), mapped(xs, s))

def same(a: T.Hash, i: Nat, b: T.Hash, j: Nat) -> Bool:
  PSBT.same(a, b) && Nat.is_eq(i, j)

def spends(xs: Inputs, +h: T.Hash, +i: Nat) -> Bool:
  match xs:
    case Nil{}: False{}
    case Tx.TxIn{Tx.OutPoint{b, j}, _, _, _} <> t: same(b, j, h, i) || spends(t, h, i)

def unique(xs: Inputs) -> Data:
  match xs:
    case Nil{}: Unit
    case Tx.TxIn{Tx.OutPoint{h, i}, _, _, _} <> +t: T.both(I.no(spends(t, h, i)), unique(t))

def shared(xs: Inputs, +ys: Inputs) -> Bool:
  match xs:
    case Nil{}: False{}
    case Tx.TxIn{Tx.OutPoint{h, i}, _, _, _} <> t: spends(ys, h, i) || shared(t, ys)

def subset(xs: Inputs, +ys: Inputs) -> Bool:
  match xs:
    case Nil{}: True{}
    case Tx.TxIn{Tx.OutPoint{h, i}, _, _, _} <> t: spends(ys, h, i) && subset(t, ys)

def equal(+a: Bool, +b: Bool, f: I.yes(a) -> I.yes(b), g: I.yes(b) -> I.yes(a)) -> {a == b : Bool}:
  match a b:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}: g({==})
    case True{} False{}: Equal.sym(Bool, False{}, True{}, f({==}))

def id(p: Tx.OutPoint) -> T.Hash:
  Tx.OutPoint{h, _} = p
  h

def slot(p: Tx.OutPoint) -> Nat:
  Tx.OutPoint{_, i} = p
  i

def unpack(+a: T.Hash, +i: Nat, +b: T.Hash, +j: Nat, +eq: {Tx.OutPoint{a, i} == Tx.OutPoint{b, j} : Tx.OutPoint}) -> I.yes(same(a, i, b, j)):
  %Equal.cong(Tx.OutPoint, T.Hash, id, Tx.OutPoint{a, i}, Tx.OutPoint{b, j}, eq) : I.yes(same(a, i, _, j))
  %Equal.cong(Tx.OutPoint, Nat, slot, Tx.OutPoint{a, i}, Tx.OutPoint{b, j}, eq) : I.yes(same(a, i, a, _))
  I.both(PSBT.same(a, a), Nat.is_eq(i, i), Bitcoin.same_refl(a), N.is_eq_refl(i))

def compare(+a: T.Hash, +i: Nat, +b: T.Hash, +j: Nat,
  inj: ({P.text(a, i) == P.text(b, j) : String} -> {Tx.OutPoint{a, i} == Tx.OutPoint{b, j} : Tx.OutPoint}) &
    ({Tx.OutPoint{a, i} == Tx.OutPoint{b, j} : Tx.OutPoint} -> {P.text(a, i) == P.text(b, j) : String})) ->
  {String.eq(P.text(a, i), P.text(b, j)) == same(a, i, b, j) : Bool}:
  (forward, backward) = inj
  equal(String.eq(P.text(a, i), P.text(b, j)), same(a, i, b, j),
    h => unpack(a, i, b, j, forward(S.eq_of_eq_true(P.text(a, i), P.text(b, j), h))),
    +h =>
      +hash = Bitcoin.same_eq(a, b, I.left(PSBT.same(a, b), Nat.is_eq(i, j), h))
      +index = N.eq_of_is_eq(i, j, I.right(PSBT.same(a, b), Nat.is_eq(i, j), h))
      %backward((%hash : {Tx.OutPoint{a, i} == Tx.OutPoint{_, j} : Tx.OutPoint}
        %index : {Tx.OutPoint{a, i} == Tx.OutPoint{a, _} : Tx.OutPoint}
        {==})) : I.yes(String.eq(P.text(a, i), _))
      S.eq_refl(P.text(a, i)))

def raw(+xs: Inputs, +h: T.Hash, +i: Nat, ok: valid(xs), +p: T.valid(h, i)) -> {member(xs, P.text(h, i)) == spends(xs, h, i) : Bool}:
  match xs:
    case Nil{}: {==}
    case Tx.TxIn{Tx.OutPoint{+a, +j}, _, _, _} <> +t:
      (head, tail) = ok
      %compare(a, j, h, i, T.text_injective(a, j, h, i, head, p)) : {String.eq(P.text(a, j), P.text(h, i)) || member(t, P.text(h, i)) == _ || spends(t, h, i) : Bool}
      %raw(t, h, i, tail, p) : {String.eq(P.text(a, j), P.text(h, i)) || member(t, P.text(h, i)) == String.eq(P.text(a, j), P.text(h, i)) || _ : Bool}
      {==}

def recorded(+xs: Inputs, +h: T.Hash, +i: Nat, ok: valid(xs), p: T.valid(h, i)) -> {L.has(P.points(xs), P.text(h, i)) == spends(xs, h, i) : Bool}:
  Equal.trans(Bool, L.has(P.points(xs), P.text(h, i)), member(xs, P.text(h, i)), spends(xs, h, i), recorded_inputs(xs, P.text(h, i)), raw(xs, h, i, ok, p))

def place(+xs: Inputs, +h: T.Hash, +i: Nat, c: T.certificate(P.text(h, i), h, i),
  e: {L.has(P.points(xs), P.text(h, i)) == spends(xs, h, i) : Bool}, miss: I.no(spends(xs, h, i)), tail: Sort.ordered(P.points(xs), "")) ->
  Sort.ordered(P.insert(P.text(h, i), P.points(xs)), ""):
  (_, ok, positive) = c
  Sort.insert(P.points(xs), P.text(h, i), "", ok, Equal.trans(Bool, L.has(P.points(xs), P.text(h, i)), spends(xs, h, i), False{}, e, miss), positive, tail)

def ordered(+xs: Inputs, ok: valid(xs), distinct: unique(xs)) -> Sort.ordered(P.points(xs), ""):
  match xs:
    case Nil{}: {==}
    case Tx.TxIn{Tx.OutPoint{+h, +i}, _, _, _} <> +t:
      (+p, +rest) = ok
      (miss, tail) = distinct
      place(t, h, i, T.encode(h, i, p), recorded(t, h, i, rest, p), miss, ordered(t, rest, tail))

law recorded_canonical:
  for +xs: Inputs
  for +asset: String
  for btc: I.yes(String.starts_with(asset, "btc:"))
  for ok: valid(xs)
  for distinct: unique(xs)
  I.yes(L.points_ok(asset, P.points(xs)))

def recorded_canonical(xs, asset, btc, ok, distinct):
  +ps = P.points(xs)
  +h = I.both(String.starts_with(asset, "btc:"), L.ordered(ps, ""), btc, ordered(xs, ok, distinct))
  %Equal.sym(Bool, String.starts_with(asset, "btc:") && L.ordered(ps, ""), True{}, h) : I.yes(List.is_empty(&2, String, ps) || _)
  B.or_true(List.is_empty(&2, String, ps))

def mapped_shared(+xs: Inputs, +ys: Inputs, a: valid(xs), +b: valid(ys)) ->
  {L.shares(P.outpoints(xs), P.points(ys)) == shared(xs, ys) : Bool}:
  match xs:
    case Nil{}: {==}
    case Tx.TxIn{Tx.OutPoint{+h, +i}, _, _, _} <> +t:
      (p, rest) = a
      %recorded(ys, h, i, b, p) : {L.has(P.points(ys), P.text(h, i)) || L.shares(P.outpoints(t), P.points(ys)) == _ || shared(t, ys) : Bool}
      %mapped_shared(t, ys, rest, b) : {L.has(P.points(ys), P.text(h, i)) || L.shares(P.outpoints(t), P.points(ys)) == L.has(P.points(ys), P.text(h, i)) || _ : Bool}
      {==}

law shared_input:
  for +xs: Inputs
  for +ys: Inputs
  for a: valid(xs)
  for b: valid(ys)
  {L.shares(P.points(xs), P.points(ys)) == shared(xs, ys) : Bool}

def shared_input(xs, ys, a, b):
  Equal.trans(Bool, L.shares(P.points(xs), P.points(ys)), L.shares(P.outpoints(xs), P.points(ys)), shared(xs, ys),
    Sort.preserved(P.outpoints(xs), Sort.Shares{P.points(ys)}), mapped_shared(xs, ys, a, b))

def mapped_subset(+xs: Inputs, +ys: Inputs, a: valid(xs), +b: valid(ys)) ->
  {L.included(P.outpoints(xs), P.points(ys)) == subset(xs, ys) : Bool}:
  match xs:
    case Nil{}: {==}
    case Tx.TxIn{Tx.OutPoint{+h, +i}, _, _, _} <> +t:
      (p, rest) = a
      %recorded(ys, h, i, b, p) : {L.has(P.points(ys), P.text(h, i)) && L.included(P.outpoints(t), P.points(ys)) == _ && subset(t, ys) : Bool}
      %mapped_subset(t, ys, rest, b) : {L.has(P.points(ys), P.text(h, i)) && L.included(P.outpoints(t), P.points(ys)) == L.has(P.points(ys), P.text(h, i)) && _ : Bool}
      {==}

law included_inputs:
  for +xs: Inputs
  for +ys: Inputs
  for a: valid(xs)
  for b: valid(ys)
  {L.included(P.points(xs), P.points(ys)) == subset(xs, ys) : Bool}

def included_inputs(xs, ys, a, b):
  Equal.trans(Bool, L.included(P.points(xs), P.points(ys)), L.included(P.outpoints(xs), P.points(ys)), subset(xs, ys),
    Sort.preserved(P.outpoints(xs), Sort.Included{P.points(ys)}), mapped_subset(xs, ys, a, b))
