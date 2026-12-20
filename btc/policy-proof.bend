import Base
import ./policy.bend as P
import ./intent.bend as I
import ./commitment-proof.bend as C
import ./threshold.bend as T
import ./threshold-proof.bend as M
import ./LAWS.bend as Laws
import ./PROOF.bend as Proof
import ../bitcoin/tx.bend as Tx
import ../bitcoin/sighash.bend as Sig
import ../amount-word-proof.bend as A
import ../spend/facts.bend as F
import ../spend/decision.bend as G
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Outs() -> Data: List<&2, Tx.TxOut>
def Names() -> Data: List<&2, String>
def Flags() -> Data: List<&2, Bool>
def Payments() -> Data: List<&2, F.Payment>

def scale_zero(n: Nat) -> {A.scale(n, 0n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(Nat, A.scale(p, 0n), 0n, scale_zero(p)) : {Nat.double(_) == 0n : Nat}
      {==}

def widen(+a: Int.U64) -> {Word.to_nat(256n, P.units(a)) == Int.U64.to_nat(a) : Nat}:
  match a:
    case Int.U64{+w}:
      +z = Word.zero(192n)
      +v = Word.to_nat(64n, w)
      %N.add_zero(v) : {Word.to_nat(256n, P.units(Int.U64{w})) == _ : Nat}
      %scale_zero(64n) : {Word.to_nat(256n, P.units(Int.U64{w})) == Nat.add(v, _) : Nat}
      %L.word_zero_nat(192n) : {Word.to_nat(256n, P.units(Int.U64{w})) == Nat.add(v, A.scale(64n, _)) : Nat}
      A.join.scaled(64n, 192n, w, z)

def aligned(os: Outs, ids: Names, cs: Flags) -> Data:
  match os ids cs:
    case Nil{} Nil{} Nil{}: Unit
    case Con{_, xs} Con{_, ys} Con{_, zs}: aligned(xs, ys, zs)
    case _ _ _: Empty

def external(os: Outs, ids: Names, cs: Flags) -> Payments:
  match os ids cs:
    case Con{Tx.TxOut{v, _}, xs} Con{id, ys} Con{False{}, zs}:
      F.Payment{id, P.units(I.amount(v))} <> external(xs, ys, zs)
    case Con{_, xs} Con{_, ys} Con{True{}, zs}: external(xs, ys, zs)
    case _ _ _: []

def total(os: Outs) -> Nat:
  match os:
    case Nil{}: 0n
    case Tx.TxOut{v, _} <> xs: Nat.add(Int.U64.to_nat(I.amount(v)), total(xs))

def change(os: Outs, cs: Flags) -> Nat:
  match os cs:
    case Con{Tx.TxOut{v, _}, xs} Con{True{}, zs}: Nat.add(Int.U64.to_nat(I.amount(v)), change(xs, zs))
    case Con{_, xs} Con{False{}, zs}: change(xs, zs)
    case _ _: 0n

def paid(xs: Payments) -> Nat:
  match xs:
    case Nil{}: 0n
    case F.Payment{_, w} <> rest: Nat.add(Word.to_nat(256n, w), paid(rest))

def step(+a: Int.U64, +p: Nat, +c: Nat, +s: Nat, h: {Nat.add(p, c) == s : Nat}) ->
  {Nat.add(Nat.add(Word.to_nat(256n, P.units(a)), p), c) == Nat.add(Int.U64.to_nat(a), s) : Nat}:
  %widen(a) : {Nat.add(Nat.add(Word.to_nat(256n, P.units(a)), p), c) == Nat.add(_, s) : Nat}
  %h : {Nat.add(Nat.add(Word.to_nat(256n, P.units(a)), p), c) == Nat.add(Word.to_nat(256n, P.units(a)), _) : Nat}
  N.add_assoc(Word.to_nat(256n, P.units(a)), p, c)

def skip(+a: Nat, +p: Nat, +c: Nat, +s: Nat, h: {Nat.add(p, c) == s : Nat}) ->
  {Nat.add(p, Nat.add(a, c)) == Nat.add(a, s) : Nat}:
  %h : {Nat.add(p, Nat.add(a, c)) == Nat.add(a, _) : Nat}
  %N.add_assoc(p, a, c) : {_ == Nat.add(a, Nat.add(p, c)) : Nat}
  %N.add_comm(a, p) : {Nat.add(_, c) == Nat.add(a, Nat.add(p, c)) : Nat}
  N.add_assoc(a, p, c)

def prepend(+a: F.Payment, +xs: Payments, +m: Maybe<&2, Payments>, h: {m == Some{xs} : Maybe<&2, Payments>}) ->
  {Maybe.bind(&2, Payments, Payments, m, rest => Some{a <> rest}) == Some{a <> xs} : Maybe<&2, Payments>}:
  %Equal.sym(Maybe<&2, Payments>, m, Some{xs}, h) :
    {Maybe.bind(&2, Payments, Payments, _, rest => Some{a <> rest}) == Some{a <> xs} : Maybe<&2, Payments>}
  {==}

def ordered(+os: Outs, +ids: Names, +cs: Flags, h: aligned(os, ids, cs)) ->
  {P.payments(os, ids, cs) == Some{external(os, ids, cs)} : Maybe<&2, Payments>}:
  match os ids cs:
    case Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} Con{_, _}: match h:
    case Nil{} Con{_, _} _: match h:
    case Con{_, _} Nil{} _: match h:
    case Con{_, _} Con{_, _} Nil{}: match h:
    case Con{Tx.TxOut{v, _}, +xs} Con{id, +ys} Con{False{}, +zs}:
      prepend(F.Payment{id, P.units(I.amount(v))}, external(xs, ys, zs), P.payments(xs, ys, zs), ordered(xs, ys, zs, h))
    case Con{Tx.TxOut{_, _}, +xs} Con{_, +ys} Con{True{}, +zs}:
      ordered(xs, ys, zs, h)

def partition(+os: Outs, +ids: Names, +cs: Flags, h: aligned(os, ids, cs)) ->
  {Nat.add(paid(external(os, ids, cs)), change(os, cs)) == total(os) : Nat}:
  match os ids cs:
    case Nil{} Nil{} Nil{}: {==}
    case Nil{} Nil{} Con{_, _}: match h:
    case Nil{} Con{_, _} _: match h:
    case Con{_, _} Nil{} _: match h:
    case Con{_, _} Con{_, _} Nil{}: match h:
    case Con{Tx.TxOut{v, _}, +xs} Con{_, +ys} Con{False{}, +zs}:
      step(I.amount(v), paid(external(xs, ys, zs)), change(xs, zs), total(xs), partition(xs, ys, zs, h))
    case Con{Tx.TxOut{v, _}, +xs} Con{_, +ys} Con{True{}, +zs}:
      skip(Int.U64.to_nat(I.amount(v)), paid(external(xs, ys, zs)), change(xs, zs), total(xs), partition(xs, ys, zs, h))

def word_plus(+n: Nat, +a: Word(n), +b: Word(n), +cap: Nat, e: {cap == L.pow2(n) : Nat}, fit: N.lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), cap)) ->
  {Word.to_nat(n, Word.add(n, a, b)) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  room : N.lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n)) = (
    %e : N.lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), _)
    fit
  )
  L.word_add_nat(n, a, b, room)

def plus(+cap: Nat, +e: {cap == L.pow2(64n) : Nat}, +a: Int.U64, +b: Int.U64, fit: N.lt(Nat.add(Int.U64.to_nat(a), Int.U64.to_nat(b)), cap)) ->
  {Int.U64.to_nat(Int.U64.add(a, b)) == Nat.add(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Nat}:
  match a b:
    case Int.U64{+x} Int.U64{+y}: word_plus(64n, x, y, cap, e, fit)

def summed(+cap: Nat, +e: {cap == L.pow2(64n) : Nat}, +os: Outs, +acc: Int.U64, fit: N.lt(Nat.add(Int.U64.to_nat(acc), total(os)), cap)) ->
  {Int.U64.to_nat(Laws.sum(os, acc)) == Nat.add(Int.U64.to_nat(acc), total(os)) : Nat}:
  match os:
    case Nil{}: N.add_zero_sym(Int.U64.to_nat(acc))
    case Tx.TxOut{Tx.Sats{+hi, +lo}, _} <> +xs:
      +v = I.amount(Tx.Sats{hi, lo})
      +a = Int.U64.to_nat(acc)
      +b = Int.U64.to_nat(v)
      +s = total(xs)
      +ab = Nat.add(a, b)
      +ok : N.lt(Nat.add(ab, s), cap) = (
        %Equal.sym(Nat, Nat.add(ab, s), Nat.add(a, Nat.add(b, s)), N.add_assoc(a, b, s)) : N.lt(_, cap)
        fit
      )
      +add = plus(cap, e, acc, v, N.lt_of_le_of_lt(ab, Nat.add(ab, s), cap, N.le_add_right(ab, s), ok))
      +next = Int.U64.add(acc, v)
      +room : N.lt(Nat.add(Int.U64.to_nat(next), s), cap) = (
        %Equal.sym(Nat, Int.U64.to_nat(next), ab, add) : N.lt(Nat.add(_, s), cap)
        ok
      )
      %N.add_assoc(a, b, s) : {Int.U64.to_nat(Laws.sum(xs, next)) == _ : Nat}
      %add : {Int.U64.to_nat(Laws.sum(xs, next)) == Nat.add(_, s) : Nat}
      summed(cap, e, xs, next, room)

def decided(post: G.Evidence -> Type, r: I.Reviewed, decision: S.Decision) -> Type:
  S.Decision{returned, result} = decision
  {returned == r : I.Reviewed} & on_some(post, result)

def exact(+cap: Nat, +e: {cap == L.pow2(64n) : Nat}, +os: Outs, +w: Int.U64, got: {I.total(os) == Some{w} : Maybe<&2, Int.U64>}, fit: N.lt(total(os), cap)) ->
  {Int.U64.to_nat(w) == total(os) : Nat}:
  +z = Int.U64.from_u32(0)
  %Equal.sym(Int.U64, w, Laws.sum(os, z), Proof.total.value(os, w, got)) : {Int.U64.to_nat(_) == total(os) : Nat}
  summed(cap, e, os, z, fit)

def difference(+a: Int.U64, +b: Int.U64, enough: N.le(Int.U64.to_nat(b), Int.U64.to_nat(a))) ->
  {Int.U64.to_nat(Int.U64.sub(a, b)) == Nat.sub(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Nat}:
  match a b:
    case Int.U64{+x} Int.U64{+y}: L.word_sub_nat(64n, x, y, enough)
def checked_fee(ok: Bool, +v: Int.U64) -> {Proof.extract(I.total.next(ok, v), v) == v : Int.U64}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def fee_exact(+a: Int.U64, +b: Int.U64, +fee: Int.U64, got: {I.fee(a, b) == Some{fee} : Maybe<&2, Int.U64>},
    +p: Nat, +s: Nat, +ha: {Int.U64.to_nat(a) == p : Nat}, +hb: {Int.U64.to_nat(b) == s : Nat}, enough: N.le(s, p)) ->
  {Int.U64.to_nat(fee) == Nat.sub(p, s) : Nat}:
  +v = Int.U64.sub(a, b)
  +e = Equal.trans(Int.U64, fee, Proof.extract(I.fee(a, b), v), v,
    Equal.cong(Maybe<&2, Int.U64>, Int.U64, m => Proof.extract(m, v), Some{fee}, I.fee(a, b),
      Equal.sym(Maybe<&2, Int.U64>, I.fee(a, b), Some{fee}, got)), checked_fee(Int.U64.is_le(b, a), v))
  +ok : N.le(Int.U64.to_nat(b), Int.U64.to_nat(a)) = (
    %Equal.sym(Nat, Int.U64.to_nat(b), s, hb) : N.le(_, Int.U64.to_nat(a))
    %Equal.sym(Nat, Int.U64.to_nat(a), p, ha) : N.le(s, _)
    enough
  )
  %Equal.sym(Int.U64, fee, v, e) : {Int.U64.to_nat(_) == Nat.sub(p, s) : Nat}
  %ha : {Int.U64.to_nat(v) == Nat.sub(_, s) : Nat}
  %hb : {Int.U64.to_nat(v) == Nat.sub(Int.U64.to_nat(a), _) : Nat}
  difference(a, b, ok)

law reviewed_spend:
  for +v: Nat
  for +ins: List<&2, Tx.TxIn>
  for +os: Outs
  for +lock: Nat
  for +prevs: Outs
  for +i: Nat
  for +x: Tx.TxIn
  for +out: Tx.TxOut
  for +key: I.Key
  for +witness: T.Octets
  for +current: {Sig.at(Tx.TxIn, ins, i) == Some{x} : Maybe<&2, Tx.TxIn>}
  for +spent: {Sig.at(Tx.TxOut, prevs, i) == Some{out} : Maybe<&2, Tx.TxOut>}
  for count: {Tx.count(Tx.TxIn, ins) == Tx.count(Tx.TxOut, prevs) : Nat}
  for +ids: Names
  for +cs: Flags
  for +rows: aligned(os, ids, cs)
  for +fee: Int.U64
  for +enough: N.le(total(os), total(prevs))
  for +cap: Nat
  for +e: {cap == L.pow2(64n) : Nat}
  for +fit: N.lt(total(prevs), cap)
  for +a: Int.U64
  for +b: Int.U64
  for inputs: {I.total(prevs) == Some{a} : Maybe<&2, Int.U64>}
  for outputs: {I.total(os) == Some{b} : Maybe<&2, Int.U64>}
  for got: {I.fee(a, b) == Some{fee} : Maybe<&2, Int.U64>}
  for +net: String
  for +signer: String
  for +own: String
  {P.evidence(True{}, I.Plan{Tx.Tx{v, ins, os, lock}, prevs}, ids, cs, fee, net, signer, own) ==
    Some{G.Evidence{F.Facts{net, signer, R.Transfer{}, net, external(os, ids, cs), P.units(fee)}, own, P.points(ins)}} : Maybe<&2, G.Evidence>} &
  ({Nat.add(Nat.add(paid(external(os, ids, cs)), change(os, cs)), Word.to_nat(256n, P.units(fee))) == total(prevs) : Nat} &
  ({I.preimage(I.Plan{Tx.Tx{v, ins, os, lock}, prevs}, i, key) == C.spec(v, ins, os, lock, prevs, i, x, out, key) : C.Preimage} &
   {T.message(I.Plan{Tx.Tx{v, ins, os, lock}, prevs}, i, witness) == Some{M.pieces(v, ins, x, Laws.outputs.bytes(os), lock, witness, out)} : C.Preimage}))

def reviewed_spend(v, ins, os, lock, prevs, i, x, out, key, witness, current, spent, count, ids, cs, rows, fee, enough, cap, e, fit, a, b, inputs, outputs, got, net, signer, own):
  diff = fee_exact(a, b, fee, got, total(prevs), total(os), exact(cap, e, prevs, a, inputs, fit),
    exact(cap, e, os, b, outputs, N.lt_of_le_of_lt(total(os), total(prevs), cap, enough, fit)), enough)
  order = ordered(os, ids, cs, rows)
  sum = partition(os, ids, cs, rows)
  +ps = external(os, ids, cs)
  facts = Equal.cong(Maybe<&2, Payments>, Maybe<&2, G.Evidence>, m => Maybe.bind(&2, Payments, G.Evidence, m, xs => Some{G.Evidence{F.Facts{net, signer, R.Transfer{}, net, xs, P.units(fee)}, own, P.points(ins)}}), P.payments(os, ids, cs), Some{ps}, order)
  balance : {Nat.add(Nat.add(paid(ps), change(os, cs)), Word.to_nat(256n, P.units(fee))) == total(prevs) : Nat} = (
    %Equal.sym(Nat, Nat.add(paid(ps), change(os, cs)), total(os), sum) : {Nat.add(_, Word.to_nat(256n, P.units(fee))) == total(prevs) : Nat}
    %Equal.sym(Nat, Word.to_nat(256n, P.units(fee)), Int.U64.to_nat(fee), widen(fee)) : {Nat.add(total(os), _) == total(prevs) : Nat}
    %Equal.sym(Nat, Int.U64.to_nat(fee), Nat.sub(total(prevs), total(os)), diff) : {Nat.add(total(os), _) == total(prevs) : Nat}
    N.add_sub_of_le(total(os), total(prevs), enough)
  )
  (facts, (balance, (C.reviewed_input(v, ins, os, lock, prevs, i, x, out, key, current, spent, count),
    M.script_all(v, ins, os, lock, prevs, i, x, out, witness, current, spent))))
