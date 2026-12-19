import Base
import ./payment.bend as P
import ./relay.bend as Relay
import ./replacement.bend as R
import ./returned.bend as Returned
import ./fee-proof.bend as Fee
import ../bitcoin/psbt.bend as Psbt
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int
import ./multifund.bend as MF
import ./multifund-proof.bend as W
import ../bitcoin/tx.bend as Tx
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/list.bend as Ls

def Bytes() -> Data:
  List<&2, Nat>

def Inputs() -> Data:
  List<&2, Tx.TxIn>

def Outputs() -> Data:
  List<&2, Tx.TxOut>

def size(+xs: Bytes, +ys: Bytes, +a: Nat, +b: Nat, x: {Tx.len(xs) == a : Nat}, y: {Tx.len(ys) == b : Nat}) ->
  {Tx.len(Tx.cat(xs, ys)) == Nat.add(a, b) : Nat}:
  %Ls.length_append_sym(&2, Nat, xs, ys) : {_ == Nat.add(a, b) : Nat}
  %x : {Nat.add(Tx.len(xs), Tx.len(ys)) == Nat.add(_, b) : Nat}
  %y : {Nat.add(Tx.len(xs), Tx.len(ys)) == Nat.add(Tx.len(xs), _) : Nat}
  {==}

def output(+s: Bytes, +hi: Nat, +lo: Nat) ->
  {Tx.len(Tx.txout(Tx.TxOut{Tx.Sats{hi, lo}, s})) == Nat.add(8n, Nat.add(Tx.len(Tx.varint(Tx.len(s))), Tx.len(s))) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.add(8n, x), Tx.len(Tx.varbytes(s)), Nat.add(Tx.len(Tx.varint(Tx.len(s))), Tx.len(s)), size(Tx.varint(Tx.len(s)), s, Tx.len(Tx.varint(Tx.len(s))), Tx.len(s), {==}, {==}))

def outputs(+ys: Outputs) -> {Tx.len(Tx.outs(ys)) == P.output_size(ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{Tx.TxOut{Tx.Sats{+hi, +lo}, +s}, +rest}:
      size(Tx.txout(Tx.TxOut{Tx.Sats{hi, lo}, s}), Tx.outs(rest), Nat.add(8n, Nat.add(Tx.len(Tx.varint(Tx.len(s))), Tx.len(s))), P.output_size(rest), output(s, hi, lo), outputs(rest))

def count(xs: Inputs) -> Nat:
  Tx.count(Tx.TxIn, xs)

def base(n: Nat, +ys: Outputs) -> Nat:
  Nat.add(8n, Nat.add(P.compact(n), P.compact(Tx.count(Tx.TxOut, ys))))

def fits(n: Nat) -> Data:
  {Tx.fits(2n, n) == True{} : Bool}

def reorder(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {(a + (b + (c + d)) : Nat) == ((a + c) + (b + d) : Nat) : Nat}:
  %N.add_assoc(a, b, Nat.add(c, d)) : {_ == ((a + c) + (b + d) : Nat) : Nat}
  N.add_add_add_comm(a, b, c, d)

def body(+xs: Inputs, +ys: Outputs, fi: fits(count(xs)), fo: fits(Tx.count(Tx.TxOut, ys))) ->
  {Tx.len(Tx.body(xs, ys)) == ((P.compact(count(xs)) + P.compact(Tx.count(Tx.TxOut, ys))) + (Tx.len(Tx.ins(xs)) + P.output_size(ys)) : Nat) : Nat}:
  +i = P.compact(count(xs))
  +o = P.compact(Tx.count(Tx.TxOut, ys))
  +a = Tx.len(Tx.ins(xs))
  +b = P.output_size(ys)
  +tail = Tx.cat(Tx.varint(Tx.count(Tx.TxOut, ys)), Tx.outs(ys))
  h = size(Tx.varint(Tx.count(Tx.TxOut, ys)), Tx.outs(ys), o, b, W.prefix(Tx.count(Tx.TxOut, ys), fo), outputs(ys))
  g = size(Tx.ins(xs), tail, a, Nat.add(o, b), {==}, h)
  %reorder(i, a, o, b) : {Tx.len(Tx.body(xs, ys)) == _ : Nat}
  size(Tx.varint(count(xs)), Tx.cat(Tx.ins(xs), tail), i, (a + (o + b) : Nat), W.prefix(count(xs), fi), g)

def weight(+tx: Tx.Tx) -> Nat:
  (3n * Tx.len(Tx.serialize.legacy(tx)) + Tx.len(Tx.serialize(tx)) : Nat)

def stripped(+xs: Inputs, +ys: Outputs) -> Nat:
  Nat.add(8n, Tx.len(Tx.body(xs, ys)))

def legacy(+v: Nat, +xs: Inputs, +ys: Outputs, +lt: Nat) ->
  {Tx.len(Tx.serialize.legacy(Tx.Tx{v, xs, ys, lt})) == stripped(xs, ys) : Nat}:
  +b = Tx.body(xs, ys)
  %Ls.length_append_sym(&2, Nat, b, Tx.le(4n, lt)) : {Nat.add(4n, _) == stripped(xs, ys) : Nat}
  %N.add_comm(4n, Tx.len(b)) : {Nat.add(4n, _) == stripped(xs, ys) : Nat}
  {==}

def total(+sw: Bool, +v: Nat, +xs: Inputs, +ys: Outputs, +lt: Nat) ->
  N.le(Tx.len(Tx.serialize.form(sw, Tx.Tx{v, xs, ys, lt})), (2n + (stripped(xs, ys) + Tx.len(Tx.witnesses(xs))) : Nat)):
  match sw:
    case False{}:
      +s = stripped(xs, ys)
      +w = Tx.len(Tx.witnesses(xs))
      %Equal.sym(Nat, Tx.len(Tx.serialize.legacy(Tx.Tx{v, xs, ys, lt})), s, legacy(v, xs, ys, lt)) : N.le(_, (2n + (s + w) : Nat))
      %N.add_assoc(2n, s, w) : N.le(s, _)
      %N.add_comm(s, 2n) : N.le(s, Nat.add(_, w))
      %N.add_assoc_sym(s, 2n, w) : N.le(s, _)
      %N.add_zero(s) : N.le(_, Nat.add(s, 2n+w))
      N.add_le_add_left(0n, 2n+w, s, N.zero_le(2n+w))
    case True{}:
      +b = Tx.body(xs, ys)
      +w = Tx.witnesses(xs)
      +n = (2n + (stripped(xs, ys) + Tx.len(w)) : Nat)
      %Ls.length_append_sym(&2, Nat, b, Tx.cat(w, Tx.le(4n, lt))) : N.le(Nat.add(6n, _), n)
      %Ls.length_append_sym(&2, Nat, w, Tx.le(4n, lt)) : N.le(Nat.add(6n, Nat.add(Tx.len(b), _)), n)
      %N.add_comm(4n, Tx.len(w)) : N.le(Nat.add(6n, Nat.add(Tx.len(b), _)), n)
      %N.add_assoc(Tx.len(b), 4n, Tx.len(w)) : N.le(Nat.add(6n, _), n)
      %N.add_comm(4n, Tx.len(b)) : N.le(Nat.add(6n, Nat.add(_, Tx.len(w))), n)
      N.le_refl(n)

def combine(+s: Nat, +w: Nat) -> {((3n * s) + (2n + (s + w)) : Nat) == (2n + ((4n * s) + w) : Nat) : Nat}:
  +a = Nat.mul(3n, s)
  %N.add_assoc(a, 2n, Nat.add(s, w)) : {_ == (2n + ((4n * s) + w) : Nat) : Nat}
  %N.add_comm(2n, a) : {Nat.add(_, Nat.add(s, w)) == (2n + ((4n * s) + w) : Nat) : Nat}
  %N.add_assoc(a, s, w) : {Nat.add(2n, _) == (2n + ((4n * s) + w) : Nat) : Nat}
  %N.add_comm(s, a) : {Nat.add(2n, Nat.add(_, w)) == (2n + ((4n * s) + w) : Nat) : Nat}
  {==}

def bound(+v: Nat, +xs: Inputs, +ys: Outputs, +lt: Nat) ->
  N.le(weight(Tx.Tx{v, xs, ys, lt}), (2n + ((4n * stripped(xs, ys)) + Tx.len(Tx.witnesses(xs))) : Nat)):
  +s = stripped(xs, ys)
  +w = Tx.len(Tx.witnesses(xs))
  +t = Tx.len(Tx.serialize(Tx.Tx{v, xs, ys, lt}))
  %combine(s, w) : N.le(weight(Tx.Tx{v, xs, ys, lt}), _)
  %Equal.sym(Nat, Tx.len(Tx.serialize.legacy(Tx.Tx{v, xs, ys, lt})), s, legacy(v, xs, ys, lt)) : N.le(((3n * _) + t : Nat), ((3n * s) + (2n + (s + w)) : Nat))
  N.add_le_add_left(t, (2n + (s + w) : Nat), Nat.mul(3n, s), total(Tx.segwit(xs), v, xs, ys, lt))

def unsigned(xs: Inputs) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{Tx.TxIn{Tx.OutPoint{id, _}, Nil{}, _, _}, rest}:
      {Tx.len(id) == 32n : Nat} & unsigned(rest)
    case Con{Tx.TxIn{_, Con{_, _}, _, _}, _}:
      Empty

def inputs(+xs: Inputs, valid: unsigned(xs)) -> {Tx.len(Tx.ins(xs)) == Nat.mul(41n, count(xs)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tx.TxIn{Tx.OutPoint{+id, +out}, Nil{}, +seq, +w}, +rest}:
      (width, more) = valid
      +bytes = Tx.cat(Tx.le(4n, out), Tx.cat(Tx.varbytes([]), Tx.le(4n, seq)))
      %N.mul_succ_sym(41n, count(rest)) : {Tx.len(Tx.cat(Tx.cat(id, bytes), Tx.ins(rest))) == _ : Nat}
      %N.add_comm(41n, Nat.mul(41n, count(rest))) : {Tx.len(Tx.cat(Tx.cat(id, bytes), Tx.ins(rest))) == _ : Nat}
      size(Tx.cat(id, bytes), Tx.ins(rest), 41n, Nat.mul(41n, count(rest)), size(id, bytes, 32n, 9n, width, {==}), inputs(rest, more))
    case Con{Tx.TxIn{+p, Con{+b, +bs}, +q, +w}, +rest}:
      +bad : Inputs = Tx.TxIn{p, b <> bs, q, w} <> rest
      Empty.absurd({Tx.len(Tx.ins(bad)) == Nat.mul(41n, count(bad)) : Nat}, valid)

def frame(+xs: Inputs, +ys: Outputs, valid: unsigned(xs), fi: fits(count(xs)), fo: fits(Tx.count(Tx.TxOut, ys))) ->
  {stripped(xs, ys) == (base(count(xs), ys) + ((41n * count(xs)) + P.output_size(ys)) : Nat) : Nat}:
  +a = Nat.add(P.compact(count(xs)), P.compact(Tx.count(Tx.TxOut, ys)))
  +b = P.output_size(ys)
  %inputs(xs, valid) : {stripped(xs, ys) == (base(count(xs), ys) + (_ + b) : Nat) : Nat}
  %body(xs, ys, fi, fo) : {stripped(xs, ys) == Nat.add(8n, _) : Nat}
  {==}

def estimate(+n: Nat, +ys: Outputs, witness: Nat) -> Nat:
  (2n + ((4n * (base(n, ys) + ((41n * n) + P.output_size(ys)))) + witness) : Nat)

def cover(+v: Nat, +xs: Inputs, +ys: Outputs, +lt: Nat, +w: Nat, valid: unsigned(xs), fi: fits(count(xs)), fo: fits(Tx.count(Tx.TxOut, ys)), hw: N.le(Tx.len(Tx.witnesses(xs)), w)) ->
  N.le(weight(Tx.Tx{v, xs, ys, lt}), estimate(count(xs), ys, w)):
  +s = Nat.mul(4n, stripped(xs, ys))
  +a = Tx.len(Tx.witnesses(xs))
  %frame(xs, ys, valid, fi, fo) : N.le(weight(Tx.Tx{v, xs, ys, lt}), (2n + ((4n * _) + w) : Nat))
  N.le_trans(weight(Tx.Tx{v, xs, ys, lt}), (2n + (s + a) : Nat), (2n + (s + w) : Nat), bound(v, xs, ys, lt), N.add_le_add_left(a, w, 2n+s, hw))

def stacks(xs: Inputs, +limit: Nat) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{Tx.TxIn{_, _, _, w}, rest}:
      N.le(Tx.len(Tx.witness(w)), limit) & stacks(rest, limit)

def stack_sum(+xs: Inputs, +limit: Nat, ok: stacks(xs, limit)) -> N.le(Tx.len(Tx.witnesses(xs)), Nat.mul(count(xs), limit)):
  match xs:
    case Nil{}:
      {==}
    case Con{Tx.TxIn{_, _, _, +w}, +rest}:
      (head, tail) = ok
      %Ls.length_append_sym(&2, Nat, Tx.witness(w), Tx.witnesses(rest)) : N.le(_, Nat.add(limit, Nat.mul(count(rest), limit)))
      N.add_le_add(Tx.len(Tx.witness(w)), Tx.len(Tx.witnesses(rest)), limit, Nat.mul(count(rest), limit), head, stack_sum(rest, limit, tail))

law multisig:
  for +v: Nat
  for +xs: Inputs
  for +ys: Outputs
  for +lt: Nat
  for +k: Nat
  for +script_size: Nat
  for valid: unsigned(xs)
  for fi: fits(count(xs))
  for fo: fits(Tx.count(Tx.TxOut, ys))
  for witnesses: stacks(xs, MF.witness(k, script_size))
  N.le(weight(Tx.Tx{v, xs, ys, lt}), MF.weight(count(xs), k, script_size, ys))

def multisig(v, xs, ys, lt, k, script_size, valid, fi, fo, witnesses):
  +limit = MF.witness(k, script_size)
  cover(v, xs, ys, lt, Nat.mul(count(xs), limit), valid, fi, fo, stack_sum(xs, limit, witnesses))

def tap(w: List<&2, Bytes>) -> Bool:
  match w:
    case [_]:
      True{}
    case _:
      False{}

def limit(w: List<&2, Bytes>) -> Nat:
  Bool.pick(Nat, tap(w), 67n, 109n)

def key(w: List<&2, Bytes>) -> Type:
  match w:
    case [sig]:
      N.le(Tx.len(sig), 65n)
    case [sig, pub]:
      N.le(Tx.len(sig), 73n) & N.le(Tx.len(pub), 33n)
    case _:
      Empty

def item(+s: Bytes, +n: Nat, +h: N.le(Tx.len(s), n), short: N.lt(n, 253n)) -> N.le(Tx.len(Tx.varbytes(s)), 1n+n):
  %Ls.length_append_sym(&2, Nat, Tx.varint(Tx.len(s)), s) : N.le(_, 1n+n)
  %Equal.sym(Nat, Tx.len(Tx.varint(Tx.len(s))), 1n, W.one(Tx.len(s), N.lt_of_le_of_lt(Tx.len(s), n, 253n, h, short))) : N.le(Nat.add(_, Tx.len(s)), 1n+n)
  h

def final_item(+s: Bytes, +n: Nat, h: N.le(Tx.len(s), n), short: N.lt(n, 253n)) -> N.le(Tx.len(Tx.stack([s])), 1n+n):
  %Ls.length_append_sym(&2, Nat, Tx.varbytes(s), []) : N.le(_, 1n+n)
  %N.add_zero_sym(Tx.len(Tx.varbytes(s))) : N.le(_, 1n+n)
  item(s, n, h, short)

def key_size(+w: List<&2, Bytes>, valid: key(w)) -> N.le(Tx.len(Tx.witness(w)), limit(w)):
  match w:
    case Nil{}:
      Empty.absurd(N.le(1n, 109n), valid)
    case [+sig]:
      final_item(sig, 65n, valid, {==})
    case [+sig, +pub]:
      (s, p) = valid
      %Ls.length_append_sym(&2, Nat, Tx.varbytes(sig), Tx.stack([pub])) : N.le(_, 108n)
      N.add_le_add(Tx.len(Tx.varbytes(sig)), Tx.len(Tx.stack([pub])), 74n, 34n, W.item(sig, s), final_item(pub, 33n, p, {==}))
    case Con{+x, Con{+y, Con{+z, +rest}}}:
      Empty.absurd(N.le(Tx.len(Tx.witness(x <> y <> z <> rest)), 109n), valid)

def keys(xs: Inputs) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{Tx.TxIn{_, _, _, w}, rest}:
      key(w) & keys(rest)

def number(xs: Inputs, +tr: Bool) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Tx.TxIn{_, _, _, w}, rest}:
      Nat.add(Bool.pick(Nat, tap(w), Bool.pick(Nat, tr, 1n, 0n), Bool.pick(Nat, tr, 0n, 1n)), number(rest, tr))

def bill(a: Nat, b: Nat) -> Nat:
  ((273n * a) + (231n * b) : Nat)

def charge(n: Nat, w: Nat) -> Nat:
  Nat.add(Nat.mul(164n, n), w)

def step(+tr: Bool, +a: Nat, +b: Nat) ->
  {(164n + (Bool.pick(Nat, tr, 67n, 109n) + bill(a, b)) : Nat) == bill(Nat.add(Bool.pick(Nat, tr, 0n, 1n), a), Nat.add(Bool.pick(Nat, tr, 1n, 0n), b)) : Nat}:
  match tr:
    case False{}:
      %N.mul_succ_sym(273n, a) : {Nat.add(273n, bill(a, b)) == Nat.add(_, Nat.mul(231n, b)) : Nat}
      %N.add_comm(273n, Nat.mul(273n, a)) : {Nat.add(273n, bill(a, b)) == Nat.add(_, Nat.mul(231n, b)) : Nat}
      {==}
    case True{}:
      %N.mul_succ_sym(231n, b) : {Nat.add(231n, bill(a, b)) == Nat.add(Nat.mul(273n, a), _) : Nat}
      %N.add_assoc(Nat.mul(273n, a), Nat.mul(231n, b), 231n) : {Nat.add(231n, bill(a, b)) == _ : Nat}
      N.add_comm(231n, bill(a, b))

def split_count(+tr: Bool, +a: Nat, +b: Nat) ->
  {1n+Nat.add(a, b) == Nat.add(Nat.add(Bool.pick(Nat, tr, 0n, 1n), a), Nat.add(Bool.pick(Nat, tr, 1n, 0n), b)) : Nat}:
  match tr:
    case True{}:
      Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), N.add_succ(a, b))
    case False{}:
      {==}

def counts(+xs: Inputs) -> {count(xs) == Nat.add(number(xs, False{}), number(xs, True{})) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{Tx.TxIn{_, _, _, +w}, +rest}:
      +a = number(rest, False{})
      +b = number(rest, True{})
      %split_count(tap(w), a, b) : {1n+count(rest) == _ : Nat}
      %counts(rest) : {1n+count(rest) == 1n+_ : Nat}
      {==}

def next_charge(+n: Nat, +x: Nat, +y: Nat) -> {charge(1n+n, Nat.add(x, y)) == Nat.add(164n, Nat.add(x, charge(n, y))) : Nat}:
  +a = Nat.mul(164n, n)
  %N.mul_succ_sym(164n, n) : {Nat.add(_, Nat.add(x, y)) == Nat.add(164n, Nat.add(x, charge(n, y))) : Nat}
  %N.add_comm(164n, a) : {Nat.add(_, Nat.add(x, y)) == Nat.add(164n, Nat.add(x, charge(n, y))) : Nat}
  %N.add_assoc(a, x, y) : {Nat.add(164n, _) == Nat.add(164n, Nat.add(x, charge(n, y))) : Nat}
  %N.add_comm(x, a) : {Nat.add(164n, Nat.add(_, y)) == Nat.add(164n, Nat.add(x, charge(n, y))) : Nat}
  %N.add_assoc(x, a, y) : {Nat.add(164n, Nat.add(Nat.add(x, a), y)) == Nat.add(164n, _) : Nat}
  {==}

def charges(+xs: Inputs, valid: keys(xs)) -> N.le(charge(count(xs), Tx.len(Tx.witnesses(xs))), bill(number(xs, False{}), number(xs, True{}))):
  match xs:
    case Nil{}:
      {==}
    case Con{Tx.TxIn{_, _, _, +w}, +rest}:
      (h, t) = valid
      +x = Tx.len(Tx.witness(w))
      +y = Tx.len(Tx.witnesses(rest))
      +a = number(rest, False{})
      +b = number(rest, True{})
      +n = count(rest)
      %step(tap(w), a, b) : N.le(charge(1n+n, Tx.len(Tx.cat(Tx.witness(w), Tx.witnesses(rest)))), _)
      %Ls.length_append_sym(&2, Nat, Tx.witness(w), Tx.witnesses(rest)) : N.le(charge(1n+n, _), Nat.add(164n, Nat.add(limit(w), bill(a, b))))
      %Equal.sym(Nat, charge(1n+n, Nat.add(x, y)), Nat.add(164n, Nat.add(x, charge(n, y))), next_charge(n, x, y)) : N.le(_, Nat.add(164n, Nat.add(limit(w), bill(a, b))))
      N.add_le_add(x, charge(n, y), limit(w), bill(a, b), key_size(w, h), charges(rest, t))

def fixed(+n: Nat, +ys: Outputs) -> Nat:
  Nat.mul(4n, Nat.add(base(n, ys), P.output_size(ys)))

def regroup(+b: Nat, +n: Nat, +o: Nat, +w: Nat) ->
  {((4n * (b + ((41n * n) + o))) + w : Nat) == ((4n * (b + o)) + charge(n, w) : Nat) : Nat}:
  +a = Nat.mul(41n, n)
  +f = Nat.mul(4n, Nat.add(b, o))
  %N.add_comm(o, a) : {((4n * (b + _)) + w : Nat) == Nat.add(f, charge(n, w)) : Nat}
  %N.add_assoc(b, o, a) : {((4n * _) + w : Nat) == Nat.add(f, charge(n, w)) : Nat}
  %N.mul_add_sym(4n, Nat.add(b, o), a) : {Nat.add(_, w) == Nat.add(f, charge(n, w)) : Nat}
  %N.mul_assoc(4n, 41n, n) : {Nat.add(Nat.add(f, _), w) == Nat.add(f, charge(n, w)) : Nat}
  N.add_assoc(f, Nat.mul(164n, n), w)

def priced(+n: Nat, +ys: Outputs, +w: Nat, +b: Nat, h: N.le(charge(n, w), b)) -> N.le(estimate(n, ys, w), (2n + (fixed(n, ys) + b) : Nat)):
  +a = ((4n * (base(n, ys) + ((41n * n) + P.output_size(ys)))) + w : Nat)
  +f = fixed(n, ys)
  %Equal.sym(Nat, a, Nat.add(f, charge(n, w)), regroup(base(n, ys), n, P.output_size(ys), w)) : N.le(Nat.add(2n, _), (2n + (f + b) : Nat))
  N.add_le_add_left(charge(n, w), b, f, h)

law single_key:
  for +v: Nat
  for +xs: Inputs
  for +ys: Outputs
  for +lt: Nat
  for valid: unsigned(xs)
  for fi: fits(count(xs))
  for fo: fits(Tx.count(Tx.TxOut, ys))
  for witnesses: keys(xs)
  N.le(weight(Tx.Tx{v, xs, ys, lt}), P.weight(number(xs, False{}), number(xs, True{}), ys))

def single_key(v, xs, ys, lt, valid, fi, fo, witnesses):
  +w = Tx.len(Tx.witnesses(xs))
  +n = count(xs)
  +a = weight(Tx.Tx{v, xs, ys, lt})
  +b = bill(number(xs, False{}), number(xs, True{}))
  +f = fixed(n, ys)
  h = cover(v, xs, ys, lt, w, valid, fi, fo, N.le_refl(w))
  %counts(xs) : N.le(a, (2n + (fixed(_, ys) + b) : Nat))
  N.le_trans(a, estimate(n, ys, w), (2n + (f + b) : Nat), h, priced(n, ys, w, b, charges(xs, witnesses)))

# Apply the shipped witness theorem once per P2WSH input.
def multisig_input(prev: Tx.OutPoint, seq: Nat, +sigs: List<&2, Bytes>, +script: Bytes, +rest: Inputs,
    short: W.short(sigs), few: N.lt(Tx.count(Bytes, [] <> List.append(&2, Bytes, sigs, [script])), 253n), +small: fits(Tx.len(script)),
    tail: stacks(rest, MF.witness(Tx.count(Bytes, sigs), Tx.len(script)))) ->
  stacks(Tx.TxIn{prev, [], seq, [] <> List.append(&2, Bytes, sigs, [script])} <> rest, MF.witness(Tx.count(Bytes, sigs), Tx.len(script))):
  (W.witness_covered(sigs, script, short, few, small), tail)

# Relay prices all single-key inputs as P2WPKH, including Taproot inputs.
def maximum(+a: Nat, +b: Nat) -> N.le(bill(a, b), bill(Nat.add(a, b), 0n)):
  %N.mul_add_sym(273n, a, b) : N.le(bill(a, b), Nat.add(_, 0n))
  %N.add_zero_sym(Nat.add(Nat.mul(273n, a), Nat.mul(273n, b))) : N.le(bill(a, b), _)
  N.add_le_add_left(Nat.mul(231n, b), Nat.mul(273n, b), Nat.mul(273n, a), N.mul_le_mul_right(231n, 273n, b, {==}))

def all_keys(+xs: Inputs, +ys: Outputs) -> N.le(P.weight(number(xs, False{}), number(xs, True{}), ys), P.weight(count(xs), 0n, ys)):
  +a = number(xs, False{})
  +b = number(xs, True{})
  +n = Nat.add(a, b)
  %Equal.sym(Nat, count(xs), n, counts(xs)) : N.le(P.weight(a, b, ys), P.weight(_, 0n, ys))
  %N.add_zero_sym(n) : N.le(P.weight(a, b, ys), (2n + (fixed(_, ys) + bill(n, 0n)) : Nat))
  N.add_le_add_left(bill(a, b), bill(n, 0n), fixed(n, ys), maximum(a, b))

def Maps() -> Data:
  List<&2, List<&2, Psbt.Entry>>

def script(maps: Maps) -> Maybe<&2, Bytes>:
  match maps:
    case Nil{}:
      None{}
    case Con{m, _}:
      Psbt.get(m, [5n])

def policy(s: Maybe<&2, Bytes>, xs: Inputs) -> Type:
  match s:
    case None{}:
      keys(xs)
    case Some{+w}:
      stacks(xs, MF.witness(Returned.threshold(w), Tx.len(w)))

def mode(+maps: Maps, +n: Nat, +ys: Outputs) -> {Relay.units(maps, n, ys) == Relay.scripted(script(maps), n, ys) : Nat}:
  match maps:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def relay_size(+s: Maybe<&2, Bytes>, +v: Nat, +xs: Inputs, +ys: Outputs, +lt: Nat, valid: unsigned(xs), fi: fits(count(xs)), fo: fits(Tx.count(Tx.TxOut, ys)), ok: policy(s, xs)) ->
  N.le(weight(Tx.Tx{v, xs, ys, lt}), Relay.scripted(s, count(xs), ys)):
  match s:
    case None{}:
      N.le_trans(weight(Tx.Tx{v, xs, ys, lt}), P.weight(number(xs, False{}), number(xs, True{}), ys), P.weight(count(xs), 0n, ys), single_key(v, xs, ys, lt, valid, fi, fo, ok), all_keys(xs, ys))
    case Some{+w}:
      multisig(v, xs, ys, lt, Returned.threshold(w), Tx.len(w), valid, fi, fo, ok)

def product(+rate: Nat, +units: Nat, +actual: Nat, h: N.le(actual, units)) ->
  N.le(Nat.mul(rate, actual), Nat.mul(4n, Nat.mul(rate, P.vbytes(units)))):
  %N.mul_left_comm(rate, 4n, P.vbytes(units)) : N.le(Nat.mul(rate, actual), _)
  N.mul_le_mul_left(actual, Nat.mul(4n, P.vbytes(units)), rate, N.le_trans(actual, units, Nat.mul(4n, P.vbytes(units)), h, Fee.covers(units, 3n)))

def floor(old: Tx.Sats, next: Tx.Sats, +rate: Nat, +units: Nat, +actual: Nat) -> Type:
  {Int.U64.is_le(Int.U64.add(Intent.amount(old), Int.U64.mul(Int.U64.from_nat(rate), Int.U64.from_nat(P.vbytes(units)))), Intent.amount(next)) == True{} : Bool} &
  N.le(actual, units) &
  N.le(Nat.mul(rate, units), Nat.mul(4n, Nat.mul(rate, P.vbytes(units)))) &
  N.le(Nat.mul(rate, actual), Nat.mul(4n, Nat.mul(rate, P.vbytes(units))))

law relay_increment:
  for +maps: Maps
  for +v: Nat
  for +xs: Inputs
  for +ys: Outputs
  for +lt: Nat
  for +old: Tx.Sats
  for +next: Tx.Sats
  for +rate: Nat
  for valid: unsigned(xs)
  for fi: fits(count(xs))
  for fo: fits(Tx.count(Tx.TxOut, ys))
  for witnesses: policy(script(maps), xs)
  for accepted: {Relay.accepts(old, next, rate, Relay.units(maps, count(xs), ys)) == True{} : Bool}
  floor(old, next, rate, Relay.units(maps, count(xs), ys), weight(Tx.Tx{v, xs, ys, lt}))

def relay_increment(maps, v, xs, ys, lt, old, next, rate, valid, fi, fo, witnesses, accepted):
  +units = Relay.units(maps, count(xs), ys)
  +actual = weight(Tx.Tx{v, xs, ys, lt})
  +h = Equal.trans(Bool, Nat.is_le(actual, units), Nat.is_le(actual, Relay.scripted(script(maps), count(xs), ys)), True{}, Equal.cong(Nat, Bool, x => Nat.is_le(actual, x), units, Relay.scripted(script(maps), count(xs), ys), mode(maps, count(xs), ys)), relay_size(script(maps), v, xs, ys, lt, valid, fi, fo, witnesses))
  (accepted, h, product(rate, units, units, N.le_refl(units)), product(rate, units, actual, h))

law short_output:
  for +s: Bytes
  for +value: Tx.Sats
  for +rest: Outputs
  for short: N.lt(Tx.len(s), 253n)
  {P.output_size(Tx.TxOut{value, s} <> rest) == ((9n + Tx.len(s)) + P.output_size(rest) : Nat) : Nat}

def short_output(s, value, rest, short):
  %W.one(Tx.len(s), short) : {P.output_size(Tx.TxOut{value, s} <> rest) == ((8n + (_ + Tx.len(s))) + P.output_size(rest) : Nat) : Nat}
  {==}

def change_count(+ys: Outputs, +s: Bytes, +a: Tx.Sats, +b: Tx.Sats) ->
  {Tx.count(Tx.TxOut, R.outputs(ys, s, a)) == Tx.count(Tx.TxOut, R.outputs(ys, s, b)) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, i => 1n+i, Tx.count(Tx.TxOut, R.outputs(rest, s, a)), Tx.count(Tx.TxOut, R.outputs(rest, s, b)), change_count(rest, s, a, b))

def change_size(+ys: Outputs, +s: Bytes, +a: Tx.Sats, +b: Tx.Sats) ->
  {P.output_size(R.outputs(ys, s, a)) == P.output_size(R.outputs(ys, s, b)) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{Tx.TxOut{_, +script}, +rest}:
      +k = (8n + (Tx.len(Tx.varint(Tx.len(script))) + Tx.len(script)) : Nat)
      Equal.cong(Nat, Nat, i => Nat.add(k, i), P.output_size(R.outputs(rest, s, a)), P.output_size(R.outputs(rest, s, b)), change_size(rest, s, a, b))

def same_price(+s: Maybe<&2, Bytes>, +n: Nat, +xs: Outputs, +ys: Outputs,
    count: {Tx.count(Tx.TxOut, xs) == Tx.count(Tx.TxOut, ys) : Nat}, size: {P.output_size(xs) == P.output_size(ys) : Nat}) ->
  {Relay.scripted(s, n, xs) == Relay.scripted(s, n, ys) : Nat}:
  match s:
    case None{}:
      +m = Nat.add(n, 0n)
      %size : {P.weight(n, 0n, xs) == (2n + ((4n * (base(m, ys) + _)) + bill(n, 0n)) : Nat) : Nat}
      %count : {P.weight(n, 0n, xs) == (2n + ((4n * ((8n + (P.compact(m) + P.compact(_))) + P.output_size(xs))) + bill(n, 0n)) : Nat) : Nat}
      {==}
    case Some{+w}:
      +k = Returned.threshold(w)
      +l = Tx.len(w)
      +r = Nat.mul(n, MF.witness(k, l))
      %size : {MF.weight(n, k, l, xs) == (2n + ((4n * (base(n, ys) + ((41n * n) + _))) + r) : Nat) : Nat}
      %count : {MF.weight(n, k, l, xs) == (2n + ((4n * ((8n + (P.compact(n) + P.compact(_))) + ((41n * n) + P.output_size(xs)))) + r) : Nat) : Nat}
      {==}

law change_value:
  for +maps: Maps
  for +n: Nat
  for +ys: Outputs
  for +s: Bytes
  for +a: Tx.Sats
  for +b: Tx.Sats
  {Relay.units(maps, n, R.outputs(ys, s, a)) == Relay.units(maps, n, R.outputs(ys, s, b)) : Nat}

def change_value(maps, n, ys, s, a, b):
  +x = R.outputs(ys, s, a)
  +y = R.outputs(ys, s, b)
  count = change_count(ys, s, a, b)
  size = change_size(ys, s, a, b)
  %Equal.sym(Nat, Relay.units(maps, n, x), Relay.scripted(script(maps), n, x), mode(maps, n, x)) : {_ == Relay.units(maps, n, y) : Nat}
  %Equal.sym(Nat, Relay.units(maps, n, y), Relay.scripted(script(maps), n, y), mode(maps, n, y)) : {Relay.scripted(script(maps), n, x) == _ : Nat}
  same_price(script(maps), n, x, y, count, size)
