import Base
import ./funding.bend as F
import ./PROOF.bend as P
import ../bitcoin/address.bend as Addr
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as Psbt
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def Ins() -> Data: List<&2, Tx.TxIn>
def Octets() -> Data: List<&2, Nat>
def One() -> Data: Result<&2, &2, String, Tx.TxOut>

def source(p: F.Parent, point: Tx.OutPoint, out: Tx.TxOut) -> Type:
  match p:
    case F.Witness{w}: {w == Some{out} : Maybe<&2, Tx.TxOut>}
    case F.Full{hash, Tx.Tx{_, _, outs, _}, _}:
      Tx.OutPoint{id, i} = point
      {hash == id : Octets} & {Sig.at(Tx.TxOut, outs, i) == Some{out} : Maybe<&2, Tx.TxOut>}

def selected(hash: Octets, id: Octets, m: Maybe<&2, Tx.TxOut>, r: One) -> Type:
  match r:
    case Fail{_}: Unit
    case Done{out}: {hash == id : Octets} & {m == Some{out} : Maybe<&2, Tx.TxOut>}

def checked(ok: Bool, +hash: Octets, +id: Octets, +out: Tx.TxOut, h: {hash == id : Octets}) ->
    selected(hash, id, Some{out}, Bool.pick(One, ok, Done{out}, Fail{"Conflicting UTXO data"})):
  match ok:
    case False{}: Unit{}
    case True{}: (h, {==})

def select(+same: Bool, +m: Maybe<&2, Tx.TxOut>, +w: Maybe<&2, Tx.TxOut>, +hash: Octets, +id: Octets,
    h: {Addr.same(hash, id) == same : Bool}) -> selected(hash, id, m, F.selected(same, m, w)):
  match same m:
    case False{} _: Unit{}
    case True{} None{}: Unit{}
    case True{} Some{+out}: checked(F.agrees(w, out), hash, id, out, P.same(hash, id, h))

def from_parent(p: F.Parent, point: Tx.OutPoint, r: One) -> Type:
  match r:
    case Fail{_}: Unit
    case Done{out}: source(p, point, out)

def full(+hash: Octets, +v: Nat, +ins: Ins, +outs: List<&2, Tx.TxOut>, +lock: Nat, +w: Maybe<&2, Tx.TxOut>, +id: Octets, +i: Nat, +r: One,
    h: selected(hash, id, Sig.at(Tx.TxOut, outs, i), r)) -> from_parent(F.Full{hash, Tx.Tx{v, ins, outs, lock}, w}, Tx.OutPoint{id, i}, r):
  match r:
    case Fail{_}: Unit{}
    case Done{_}: h

def prev(+p: F.Parent, +main: Bool, +point: Tx.OutPoint) -> from_parent(p, point, F.prev(p, point, main)):
  match p main point:
    case F.Witness{_} True{} _: Unit{}
    case F.Witness{None{}} False{} _: Unit{}
    case F.Witness{Some{_}} False{} _: {==}
    case F.Full{+hash, Tx.Tx{+v, +ins, +outs, +lock}, +w} _ Tx.OutPoint{+id, +i}:
      full(hash, v, ins, outs, lock, w, id, i, F.selected(Addr.same(hash, id), Sig.at(Tx.TxOut, outs, i), w),
        select(Addr.same(hash, id), Sig.at(Tx.TxOut, outs, i), w, hash, id, {==}))

def rows(ins: Ins, parents: F.Parents, os: List<&2, Tx.TxOut>, flags: List<&2, Bool>) -> Type:
  match ins parents os flags:
    case Nil{} Nil{} Nil{} Nil{}: Unit
    case Con{Tx.TxIn{point, _, _, _}, xs} Con{+p, ps} Con{o, tail} Con{f, fs}:
      source(p, point, o) & {f == F.full(p) : Bool} & rows(xs, ps, tail, fs)
    case _ _ _ _: Empty

def sources(ins: Ins, parents: F.Parents, data: F.Funding) -> Type:
  F.Funding{os, flags} = data
  rows(ins, parents, os, flags)

def holds(ins: Ins, parents: F.Parents, result: F.Checked) -> Type:
  match result:
    case Fail{_}: Unit
    case Done{data}: sources(ins, parents, data)

def prefix(+head: One, +tail: F.Checked, +point: Tx.OutPoint, +script: Octets, +seq: Nat, +ws: List<&2, Octets>, +p: F.Parent, +xs: Ins, +ps: F.Parents,
    one: from_parent(p, point, head), rest: holds(xs, ps, tail)) ->
    holds(Tx.TxIn{point, script, seq, ws} <> xs, p <> ps,
      Result.bind(&2, &2, String, Tx.TxOut, F.Funding, head, out => Result.bind(&2, &2, String, F.Funding, F.Funding, tail, r => Done{F.cons(out, F.full(p), r)}))):
  match head tail:
    case Fail{_} _: Unit{}
    case Done{_} Fail{_}: Unit{}
    case Done{_} Done{F.Funding{_, _}}: (one, ({==}, rest))

def step(seen: Set() & Bool, +coinbase: Bool, +key: String, +point: Tx.OutPoint, +script: Octets, +seq: Nat, +ws: List<&2, Octets>, +p: F.Parent, +xs: Ins, +ps: F.Parents, +main: Bool,
    ih: @s: Set() -> holds(xs, ps, F.collect(xs, ps, s, main))) ->
    holds(Tx.TxIn{point, script, seq, ws} <> xs, p <> ps, F.step(seen, coinbase, key, point, p, main, s => F.collect(xs, ps, s, main))):
  match seen coinbase:
    case (_, True{}) _: Unit{}
    case (_, False{}) True{}: Unit{}
    case (+s, False{}) False{}:
      prefix(F.prev(p, point, main), F.collect(xs, ps, Set.add(s, key), main), point, script, seq, ws, p, xs, ps, prev(p, main, point), ih(Set.add(s, key)))

def collect(+ins: Ins, +parents: F.Parents, seen: Set(), +main: Bool) -> holds(ins, parents, F.collect(ins, parents, seen, main)):
  match ins parents:
    case Nil{} Nil{}: Unit{}
    case Nil{} Con{_, _}: Unit{}
    case Con{Tx.TxIn{Tx.OutPoint{_, _}, _, _, _}, _} Nil{}: Unit{}
    case Con{Tx.TxIn{Tx.OutPoint{+id, +i}, +script, +seq, +ws}, +xs} Con{+p, +ps}:
      +key = Bytes.to_hex(Tx.to_bytes(Tx.cat(id, Tx.le(4n, i))))
      step(Set.has(seen, key), Nat.is_eq(i, 4294967295n) && Psbt.same(id, Addr.zeros(32n)), key, Tx.OutPoint{id, i}, script, seq, ws, p, xs, ps, main,
        next => collect(xs, ps, next, main))

law referenced_parents:
  for +ins: Ins
  for +parents: F.Parents
  for +main: Bool
  for +data: F.Funding
  for success: {F.collect(ins, parents, Set.new(), main) == Done{data} : F.Checked}
  sources(ins, parents, data)

def referenced_parents(ins, parents, main, data, success):
  %success : holds(ins, parents, _)
  collect(ins, parents, Set.new(), main)
