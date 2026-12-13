import Base
import ./LAWS.bend as Laws
import ./intent.bend as Intent
import ../bitcoin/address.bend as Addr
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/nat.bend as MNat

def FalseOnly(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def impossible(e: {False{} == True{} : Bool}) -> Empty:
  %e : FalseOnly(_)
  Unit{}

def and.left(a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, impossible(e))

def and.right(a: Bool, +b: Bool, e: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      Empty.absurd({b == True{} : Bool}, impossible(e))

def same(+a: List<&2, Nat>, +b: List<&2, Nat>, +e: {Addr.same(a, b) == True{} : Bool}) -> {a == b : List<&2, Nat>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      %MNat.eq_of_is_eq(x, y, and.left(Nat.is_eq(x, y), Addr.same(xs, ys), e)) : {Con{x, xs} == Con{_, ys} : List<&2, Nat>}
      %same(xs, ys, and.right(Nat.is_eq(x, y), Addr.same(xs, ys), e)) : {Con{x, xs} == Con{x, _} : List<&2, Nat>}
      {==}
    case Nil{} Con{+y, +ys}:
      Empty.absurd({Nil{} == Con{y, ys} : List<&2, Nat>}, impossible(e))
    case Con{+x, +xs} Nil{}:
      Empty.absurd({Con{x, xs} == Nil{} : List<&2, Nat>}, impossible(e))

def row.checked(b: Bool, +dst: Addr.Script, +v: Tx.Sats, +raw: List<&2, Nat>, e: {Addr.same(raw, Addr.script(dst)) == b : Bool}) ->
  {Laws.recover(Intent.row.checked(b, Intent.Row{dst, v})) == Bool.pick(Maybe<&2, Tx.TxOut>, b, Some{Tx.TxOut{v, raw}}, None{}) : Maybe<&2, Tx.TxOut>}:
  match b:
    case False{}:
      {==}
    case True{}:
      %same(raw, Addr.script(dst), e) : {Some{Tx.TxOut{v, _}} == Some{Tx.TxOut{v, raw}} : Maybe<&2, Tx.TxOut>}
      {==}

def row.from(m: Maybe<&2, Addr.Script>, +v: Tx.Sats, +raw: List<&2, Nat>) ->
  {Laws.recover(Intent.row.from(m, v, raw)) == Laws.canonical(m, v, raw) : Maybe<&2, Tx.TxOut>}:
  match m:
    case None{}:
      {==}
    case Some{+dst}:
      row.checked(Addr.same(raw, Addr.script(dst)), dst, v, raw, {==})

def Laws.displayed_output(a, raw):
  row.from(Addr.script.of(raw), a, raw)

def Laws.spent_script(s, dst, ok):
  match s:
    case Intent.Spend{_, _, Tx.TxOut{_, +raw}}:
      same(raw, Addr.script(dst), ok)

def Laws.funding_output(prefix, prev, suffix):
  match prefix:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Laws.funding_output(rest, prev, suffix)

def Laws.selected_previous(tx, prefix, prev, suffix):
  +p = {Intent.Plan{tx, List.append(&2, Tx.TxOut, prefix, Con{prev, suffix})} : Intent.Plan}
  +i = Tx.count(Tx.TxOut, prefix)
  %Equal.sym(Maybe<&2, Tx.TxOut>, Sig.at(Tx.TxOut, Intent.spent(p), i), Some{prev}, Laws.funding_output(prefix, prev, suffix)) :
    {Intent.selected(_, p, i) == Some{Intent.Spend{p, i, prev}} : Maybe<&2, Intent.Spend>}
  {==}

def outputs(+os: List<&2, Tx.TxOut>) -> {Tx.outs(os) == Laws.outputs.bytes(os) : List<&2, Nat>}:
  match os:
    case Nil{}:
      {==}
    case Con{Tx.TxOut{Tx.Sats{+hi, +lo}, +sc}, +rest}:
      +o = {Tx.TxOut{Tx.Sats{hi, lo}, sc} : Tx.TxOut}
      %outputs(rest) : {Tx.cat(Tx.txout(o), Tx.outs(rest)) == Tx.cat(Laws.output.bytes(o), _) : List<&2, Nat>}
      {==}

def amounts(+os: List<&2, Tx.TxOut>) -> {Sig.amounts(os) == Laws.amounts.bytes(os) : List<&2, Nat>}:
  match os:
    case Nil{}:
      {==}
    case Con{Tx.TxOut{Tx.Sats{+hi, +lo}, _}, +rest}:
      +a = {Tx.Sats{hi, lo} : Tx.Sats}
      %amounts(rest) : {Tx.cat(Sig.amount(a), Sig.amounts(rest)) == Tx.cat(Laws.sat.bytes(a), _) : List<&2, Nat>}
      {==}

def scripts(+os: List<&2, Tx.TxOut>) -> {Sig.scripts(os) == Laws.scripts.bytes(os) : List<&2, Nat>}:
  match os:
    case Nil{}:
      {==}
    case Con{Tx.TxOut{_, +sc}, +rest}:
      %scripts(rest) : {Tx.cat(Tx.varbytes(sc), Sig.scripts(rest)) == Tx.cat(Tx.varbytes(sc), _) : List<&2, Nat>}
      {==}

def Laws.segwit_all(v, ins, outs, lock, prevs, i, x, out, hash, current, spent):
  match x out:
    case Tx.TxIn{Tx.OutPoint{+id, +n}, +ss, +seq, +ws} Tx.TxOut{Tx.Sats{+hi, +lo}, +sc}:
      +p = {Tx.TxIn{Tx.OutPoint{id, n}, ss, seq, ws} : Tx.TxIn}
      +a = {Tx.Sats{hi, lo} : Tx.Sats}
      %Equal.sym(Maybe<&2, Tx.TxIn>, Sig.at(Tx.TxIn, ins, i), Some{p}, current) :
        {Sig.bip143.go(_, Some{Sig.Hashed2{Tx.outs(outs)}}, False{}, 1n, v, ins, lock, Addr.script(Addr.P2PKH{hash}), a, 1n) == Some{Laws.all143(v, ins, p, outs, lock, hash, Tx.TxOut{a, sc})} : Maybe<&2, List<&2, Sig.Piece>>}
      %outputs(outs) : {Some{Laws.pieces143(v, ins, p, Tx.outs(outs), lock, hash, Tx.TxOut{a, sc})} == Some{Laws.pieces143(v, ins, p, _, lock, hash, Tx.TxOut{a, sc})} : Maybe<&2, List<&2, Sig.Piece>>}
      {==}

def tap.fields(+v: Nat, +ins: List<&2, Tx.TxIn>, +outs: List<&2, Tx.TxOut>, +lock: Nat, +prevs: List<&2, Tx.TxOut>, +i: Nat, +t: Nat) ->
  {Laws.pieces341(v, ins, Tx.outs(outs), lock, Sig.amounts(prevs), Sig.scripts(prevs), i, t) == Laws.all341(v, ins, outs, lock, prevs, i, t) : List<&2, Sig.Piece>}:
  %outputs(outs) : {Laws.pieces341(v, ins, Tx.outs(outs), lock, Sig.amounts(prevs), Sig.scripts(prevs), i, t) == Laws.pieces341(v, ins, _, lock, Laws.amounts.bytes(prevs), Laws.scripts.bytes(prevs), i, t) : List<&2, Sig.Piece>}
  %amounts(prevs) : {Laws.pieces341(v, ins, Tx.outs(outs), lock, Sig.amounts(prevs), Sig.scripts(prevs), i, t) == Laws.pieces341(v, ins, Tx.outs(outs), lock, _, Laws.scripts.bytes(prevs), i, t) : List<&2, Sig.Piece>}
  %scripts(prevs) : {Laws.pieces341(v, ins, Tx.outs(outs), lock, Sig.amounts(prevs), Sig.scripts(prevs), i, t) == Laws.pieces341(v, ins, Tx.outs(outs), lock, Sig.amounts(prevs), _, i, t) : List<&2, Sig.Piece>}
  {==}

def is_eq(+a: Nat, +b: Nat, e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %e : {Nat.is_eq(a, _) == True{} : Bool}
  MNat.is_eq_refl(a)

def tap.ok(+b: Nat, +v: Nat, +ins: List<&2, Tx.TxIn>, +outs: List<&2, Tx.TxOut>, +lock: Nat, +prevs: List<&2, Tx.TxOut>, +i: Nat, +x: Tx.TxIn, +out: Tx.TxOut,
  current: {Sig.at(Tx.TxIn, ins, i) == Some{x} : Maybe<&2, Tx.TxIn>},
  spent: {Sig.at(Tx.TxOut, prevs, i) == Some{out} : Maybe<&2, Tx.TxOut>},
  +count: {Tx.count(Tx.TxIn, ins) == Tx.count(Tx.TxOut, prevs) : Nat},
  back: {Sig.back341(b, outs, i) == Some{[]} : Maybe<&2, List<&2, Sig.Piece>>},
  ready: {Sig.bip341.go(Some{x}, Some{out}, Some{Sig.Ext{0n, []}}, Some{[]}, False{}, b, b, v, ins, outs, prevs, lock, i) == Some{Laws.pieces341(v, ins, Tx.outs(outs), lock, Sig.amounts(prevs), Sig.scripts(prevs), i, b)} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  {Sig.bip341.ok(Nat.is_eq(Tx.count(Tx.TxIn, ins), Tx.count(Tx.TxOut, prevs)), False{}, b, b, v, ins, outs, prevs, lock, i, None{}) == Some{Laws.all341(v, ins, outs, lock, prevs, i, b)} : Maybe<&2, List<&2, Sig.Piece>>}:
  +want = Laws.all341(v, ins, outs, lock, prevs, i, b)
  %Equal.sym(Bool, Nat.is_eq(Tx.count(Tx.TxIn, ins), Tx.count(Tx.TxOut, prevs)), True{}, is_eq(Tx.count(Tx.TxIn, ins), Tx.count(Tx.TxOut, prevs), count)) :
    {Sig.bip341.ok(_, False{}, b, b, v, ins, outs, prevs, lock, i, None{}) == Some{want} : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Tx.TxIn>, Sig.at(Tx.TxIn, ins, i), Some{x}, current) :
    {Sig.bip341.go(_, Sig.at(Tx.TxOut, prevs, i), Some{Sig.Ext{0n, []}}, Sig.back341(b, outs, i), False{}, b, b, v, ins, outs, prevs, lock, i) == Some{want} : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Tx.TxOut>, Sig.at(Tx.TxOut, prevs, i), Some{out}, spent) :
    {Sig.bip341.go(Some{x}, _, Some{Sig.Ext{0n, []}}, Sig.back341(b, outs, i), False{}, b, b, v, ins, outs, prevs, lock, i) == Some{want} : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, List<&2, Sig.Piece>>, Sig.back341(b, outs, i), Some{[]}, back) :
    {Sig.bip341.go(Some{x}, Some{out}, Some{Sig.Ext{0n, []}}, _, False{}, b, b, v, ins, outs, prevs, lock, i) == Some{want} : Maybe<&2, List<&2, Sig.Piece>>}
  +built = Laws.pieces341(v, ins, Tx.outs(outs), lock, Sig.amounts(prevs), Sig.scripts(prevs), i, b)
  %Equal.sym(Maybe<&2, List<&2, Sig.Piece>>, Sig.bip341.go(Some{x}, Some{out}, Some{Sig.Ext{0n, []}}, Some{[]}, False{}, b, b, v, ins, outs, prevs, lock, i), Some{built}, ready) :
    {_ == Some{want} : Maybe<&2, List<&2, Sig.Piece>>}
  %tap.fields(v, ins, outs, lock, prevs, i, b) : {Some{built} == Some{_} : Maybe<&2, List<&2, Sig.Piece>>}
  {==}

def Laws.taproot_all(v, ins, outs, lock, prevs, i, x, out, mode, current, spent, count):
  match x out mode:
    case Tx.TxIn{Tx.OutPoint{+id, +n}, +ss, +seq, +ws} Tx.TxOut{+a, +sc} Intent.Default{}:
      tap.ok(0n, v, ins, outs, lock, prevs, i, Tx.TxIn{Tx.OutPoint{id, n}, ss, seq, ws}, Tx.TxOut{a, sc}, current, spent, count, {==}, {==})
    case Tx.TxIn{Tx.OutPoint{+id, +n}, +ss, +seq, +ws} Tx.TxOut{+a, +sc} Intent.All{}:
      tap.ok(1n, v, ins, outs, lock, prevs, i, Tx.TxIn{Tx.OutPoint{id, n}, ss, seq, ws}, Tx.TxOut{a, sc}, current, spent, count, {==}, {==})

def total(+xs: List<&2, Tx.TxOut>, ok: Bool, +acc: Int.U64) ->
  {Intent.total.go(xs, ok, acc) == Bool.pick(Maybe<&2, Int.U64>, Bool.and(ok, Laws.fits(xs, Intent.max.money(), acc)), Some{Laws.sum(xs, acc)}, None{}) : Maybe<&2, Int.U64>}:
  match xs ok:
    case _ False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{Tx.TxOut{Tx.Sats{+hi, +lo}, _}, +rest} True{}:
      +v = Intent.amount(Tx.Sats{hi, lo})
      total(rest, Int.U64.is_le(v, Int.U64.sub(Intent.max.money(), acc)), Int.U64.add(acc, v))

def Laws.reviewed_total(xs, acc):
  total(xs, True{}, acc)

def extract(m: Maybe<&2, Int.U64>, fallback: Int.U64) -> Int.U64:
  match m:
    case Some{v}:
      v
    case None{}:
      fallback

def bound_value(ok: Bool, +n: Int.U64) ->
  {extract(Bool.pick(Maybe<&2, Int.U64>, ok, Some{n}, None{}), n) == n : Int.U64}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def total.value(+xs: List<&2, Tx.TxOut>, +n: Int.U64, e: {Intent.total(xs) == Some{n} : Maybe<&2, Int.U64>}) ->
  {n == Laws.sum(xs, Int.U64.from_u32(0)) : Int.U64}:
  +zero = Int.U64.from_u32(0)
  +max = Intent.max.money()
  +v = Laws.sum(xs, zero)
  +eq = Equal.trans(Maybe<&2, Int.U64>, Some{n}, Intent.total(xs), Laws.bounded(xs, max, zero),
    Equal.sym(Maybe<&2, Int.U64>, Intent.total(xs), Some{n}, e), Laws.reviewed_total(xs, zero))
  Equal.trans(Int.U64, n, extract(Laws.bounded(xs, max, zero), v), v,
    Equal.cong(Maybe<&2, Int.U64>, Int.U64, m => extract(m, v), Some{n}, Laws.bounded(xs, max, zero), eq),
    bound_value(Laws.fits(xs, max, zero), v))

def fee.case(ok: Bool, +v: Int.U64) ->
  {Intent.total.next(ok, v) == Bool.pick(Maybe<&2, Int.U64>, ok, Some{v}, None{}) : Maybe<&2, Int.U64>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.reviewed_fee(p, paid, sent, a, b):
  +ok = Int.U64.is_le(sent, paid)
  %total.value(Intent.spent(p), paid, a) : {Intent.fee(paid, sent) == Bool.pick(Maybe<&2, Int.U64>, ok, Some{Int.U64.sub(_, Laws.sum(Intent.outputs(p), Int.U64.from_u32(0)))}, None{}) : Maybe<&2, Int.U64>}
  %total.value(Intent.outputs(p), sent, b) : {Intent.fee(paid, sent) == Bool.pick(Maybe<&2, Int.U64>, ok, Some{Int.U64.sub(paid, _)}, None{}) : Maybe<&2, Int.U64>}
  fee.case(ok, Int.U64.sub(paid, sent))

def Laws.coverage_step(segwit, unverified, choice, full):
  match choice full:
    case Intent.Skip{} True{}:
      {==}
    case Intent.Skip{} False{}:
      {==}
    case Intent.Owned{False{}, _, _} _:
      {==}
    case Intent.Owned{True{}, _, _} _:
      {==}
    case Intent.Refuse{} _:
      {==}

def Laws.coverage_gate(segwit, unverified):
  match segwit:
    case False{}:
      {==}
    case True{}:
      {==}
