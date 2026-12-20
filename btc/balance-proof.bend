import Base
import ./intent.bend as I
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Outs() -> Data: List<&2, Tx.TxOut>

def total(os: Outs) -> Nat:
  match os:
    case Nil{}: 0n
    case Tx.TxOut{v, _} <> xs: Nat.add(Int.U64.to_nat(I.amount(v)), total(xs))

def value(a: Int.U64) -> Nat: Int.U64.to_nat(a)

def compare(+a: Int.U64, +b: Int.U64, ok: {Int.U64.is_le(a, b) == True{} : Bool}) -> N.le(value(a), value(b)):
  match a b:
    case Int.U64{+x} Int.U64{+y}:
      %L.word_cmp_nat(64n, x, y) : {Cmp.is_le(_) == True{} : Bool}
      ok

def bound(+a: Int.U64, +cap: Nat, e: {cap == L.pow2(64n) : Nat}) -> N.lt(value(a), cap):
  match a:
    case Int.U64{+w}:
      %Equal.sym(Nat, cap, L.pow2(64n), e) : N.lt(Word.to_nat(64n, w), _)
      L.word_to_nat_lt(64n, w)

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

def difference(+a: Int.U64, +b: Int.U64, enough: N.le(Int.U64.to_nat(b), Int.U64.to_nat(a))) ->
  {Int.U64.to_nat(Int.U64.sub(a, b)) == Nat.sub(Int.U64.to_nat(a), Int.U64.to_nat(b)) : Nat}:
  match a b:
    case Int.U64{+x} Int.U64{+y}: L.word_sub_nat(64n, x, y, enough)

def room(+a: Int.U64, +b: Int.U64, +max: Int.U64, +ha: N.le(value(a), value(max)), ok: {Int.U64.is_le(b, Int.U64.sub(max, a)) == True{} : Bool}) ->
    N.le(Nat.add(value(a), value(b)), value(max)):
  +m = value(max)
  +x = value(a)
  %N.add_sub_of_le(x, m, ha) : N.le(Nat.add(x, value(b)), _)
  %difference(max, a, ha) : N.le(Nat.add(x, value(b)), Nat.add(x, _))
  N.add_le_add_left(value(b), value(Int.U64.sub(max, a)), x, compare(b, Int.U64.sub(max, a), ok))

def exact(r: Maybe<&2, Int.U64>, n: Nat) -> Type:
  match r:
    case None{}: Unit
    case Some{a}: {value(a) == n : Nat}

def stopped(os: Outs, +acc: Int.U64, n: Nat) -> exact(I.total.go(os, False{}, acc), n):
  match os:
    case Nil{}: Unit{}
    case Con{Tx.TxOut{_, _}, _}: Unit{}

def step(+cap: Nat, +e: {cap == L.pow2(64n) : Nat}, +xs: Outs, +a: Int.U64, +b: Int.U64, +ok: Bool, +ha: N.le(value(a), value(I.max.money())),
    ih: @+x: Int.U64 -> N.le(value(x), value(I.max.money())) -> exact(I.total.go(xs, True{}, x), Nat.add(value(x), total(xs))),
    h: {Int.U64.is_le(b, Int.U64.sub(I.max.money(), a)) == ok : Bool}) ->
    exact(I.total.go(xs, ok, Int.U64.add(a, b)), Nat.add(value(a), Nat.add(value(b), total(xs)))):
  match ok:
    case False{}: stopped(xs, Int.U64.add(a, b), Nat.add(value(a), Nat.add(value(b), total(xs))))
    case True{}:
      +max = I.max.money()
      +sum = Nat.add(value(a), value(b))
      +next = Int.U64.add(a, b)
      +fit = room(a, b, max, ha, h)
      +add = plus(cap, e, a, b, N.lt_of_le_of_lt(sum, value(max), cap, fit, bound(max, cap, e)))
      +valid : N.le(value(next), value(max)) = (
        %Equal.sym(Nat, value(next), sum, add) : N.le(_, value(max))
        fit
      )
      %N.add_assoc(value(a), value(b), total(xs)) : exact(I.total.go(xs, True{}, next), _)
      %add : exact(I.total.go(xs, True{}, next), Nat.add(_, total(xs)))
      ih(next, valid)

def go(+os: Outs, +acc: Int.U64, +valid: N.le(value(acc), value(I.max.money()))) ->
    exact(I.total.go(os, True{}, acc), Nat.add(value(acc), total(os))):
  match os:
    case Nil{}: N.add_zero_sym(value(acc))
    case Tx.TxOut{+v, _} <> +xs:
      +b = I.amount(v)
      step(L.pow2(64n), {==}, xs, acc, b, Int.U64.is_le(b, Int.U64.sub(I.max.money(), acc)), valid, +x => h => go(xs, x, h), {==})

def summed(+os: Outs) -> exact(I.total(os), total(os)):
  go(os, Int.U64.from_u32(0), N.zero_le(value(I.max.money())))

def balanced(r: Maybe<&2, Int.U64>, p: Nat, s: Nat) -> Type:
  match r:
    case None{}: Unit
    case Some{fee}: {Nat.add(s, value(fee)) == p : Nat}

def fee(+a: Int.U64, +b: Int.U64, +ok: Bool, +eq: {Int.U64.is_le(b, a) == ok : Bool}) ->
    balanced(I.total.next(ok, Int.U64.sub(a, b)), value(a), value(b)):
  match ok:
    case False{}: Unit{}
    case True{}:
      +le = compare(b, a, eq)
      %Equal.sym(Nat, value(Int.U64.sub(a, b)), Nat.sub(value(a), value(b)), difference(a, b, le)) : {Nat.add(value(b), _) == value(a) : Nat}
      N.add_sub_of_le(value(b), value(a), le)
