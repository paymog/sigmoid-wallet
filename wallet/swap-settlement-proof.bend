import Base
import ./swap-settlement.bend as S
import ./base-receipt.bend as Fee
import ./change-number-proof.bend as W
import ./delta.bend as D
import ./delta-proof.bend as Delta
import ../amount-math.bend as M
import ../amount-word.bend as Bytes
import ../amount-word-proof.bend as Words
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def valid(field: Fee.Field) -> Data:
  match field:
    case None{}: Unit
    case Some{xs}: W.word(xs)

def conserved(amount: Nat, low: Fee.Field, high: Fee.Field) -> Bool:
  match low high:
    case Some{a} Some{b}: Nat.is_eq(Nat.add(W.value(a),amount),W.value(b))
    case _ _: True{}

def delivered(x: M.Octets, y: M.Octets, debit: Fee.Field, credit: Fee.Field, ib: Fee.Field, ia: Fee.Field, ob: Fee.Field, oa: Fee.Field) -> Bool:
  match debit credit:
    case Some{+a} Some{+b}:
      (conserved(W.value(a),ia,ib) && conserved(W.value(b),ob,oa)) &&
      (Nat.is_eq(W.value(a),W.value(x)) && Nat.is_le(W.value(y),W.value(b)))
    case _ _: False{}

def iff(+v: S.Verdict, +ok: Bool) -> Type:
  ({v == S.Complete{} : S.Verdict} -> {ok == True{} : Bool}) &
  ({ok == True{} : Bool} -> {v == S.Complete{} : S.Verdict})

# For vaults y is zero: a zero mint counts, a missing mint or short burn does not.
# A wrapped balance difference must never count as a transfer.
law exact:
  for +x: M.Octets
  for +y: M.Octets
  for +a: Fee.Field
  for +b: Fee.Field
  for +ib: Fee.Field
  for +ia: Fee.Field
  for +ob: Fee.Field
  for +oa: Fee.Field
  for hx: W.word(x)
  for hy: W.word(y)
  for +ha: valid(a)
  for +hb: valid(b)
  for hib: valid(ib)
  for hia: valid(ia)
  for hob: valid(ob)
  for hoa: valid(oa)
  iff(S.classify(256n,S.word(x),S.word(y),S.evidence(a,True{},ib,ia),S.evidence(b,False{},ob,oa)),
      delivered(x,y,a,b,ib,ia,ob,oa))

def reverse(xs: M.Octets, acc: M.Octets) -> M.Octets:
  List.reverse.go(&2,Nat,xs,acc)

def bounded(+xs: M.Octets, +acc: M.Octets, +h: W.valid(xs), digits: M.bounded(acc,256n)) -> M.bounded(reverse(xs,acc),256n):
  match xs:
    case Nil{}: digits
    case x <> tail: bounded(tail,x <> acc,W.rest(x,tail,h),(W.low(x,tail,h),digits))

def length(+xs: M.Octets, +acc: M.Octets) -> {W.len(reverse(xs,acc)) == Nat.add(W.len(xs),W.len(acc)) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> tail:
      %N.add_succ(W.len(tail),W.len(acc)) : {W.len(reverse(tail,x <> acc)) == _ : Nat}
      length(tail,x <> acc)

def endian(+xs: M.Octets, +acc: M.Octets) ->
  {M.little(reverse(xs,acc),256n) == M.big(xs,256n,M.little(acc,256n)) : Nat}:
  match xs:
    case Nil{}: {==}
    case x <> tail:
      %N.add_comm(x,Nat.mul(256n,M.little(acc,256n))) : {M.little(reverse(tail,x <> acc),256n) == M.big(tail,256n,_) : Nat}
      endian(tail,x <> acc)

def number(+xs: M.Octets, +h: W.word(xs)) -> {Word.to_nat(256n,S.word(xs)) == W.value(xs) : Nat}:
  valid = bounded(xs,[],W.bytes(xs,h),Unit{})
  eq = endian(xs,[])
  +ys = reverse(xs,[])
  +size = Equal.trans(Nat,W.len(ys),Nat.add(W.len(xs),0n),32n,length(xs,[]),Equal.trans(Nat,Nat.add(W.len(xs),0n),W.len(xs),32n,N.add_zero(W.len(xs)),W.width(xs,h)))
  %size : {Word.to_nat(Bytes.width(_),Bytes.from_le(_,ys)) == W.value(xs) : Nat}
  Equal.trans(Nat,Word.to_nat(Bytes.width(W.len(ys)),Bytes.from_le(W.len(ys),ys)),M.little(ys,256n),W.value(xs),Words.from_le(ys,valid),eq)

# A zero output against a positive preview is a loss, not unsigned wraparound.
law difference:
  for +preview: M.Octets
  for +actual: M.Octets
  for hp: W.word(preview)
  for ha: W.word(actual)
  Delta.applies(256n,W.value(preview),W.value(actual),S.difference(preview,S.word(actual)))

def difference(preview,actual,hp,ha):
  +change = S.difference(preview,S.word(actual))
  %number(preview,hp) : Delta.applies(256n,_,W.value(actual),change)
  %number(actual,ha) : Delta.applies(256n,Word.to_nat(256n,S.word(preview)),_,change)
  Delta.reconstruct(256n,S.word(preview),S.word(actual))

def cancel(+a: Nat, +b: Nat, +c: Nat) -> {Nat.is_eq(b,c) == Nat.is_eq(Nat.add(a,b),Nat.add(a,c)) : Bool}:
  match a:
    case 0n: {==}
    case 1n+k: cancel(k,b,c)

def change(up: Bool, +n: Nat, +amount: Word(n), +a: Word(n), +b: Word(n),
           h: {Nat.is_le(Word.to_nat(n,a),Word.to_nat(n,b)) == up : Bool}) ->
  {S.agrees(n,amount,D.subtract(up,n,a,b)) == Nat.is_eq(Nat.add(Word.to_nat(n,a),Word.to_nat(n,amount)),Word.to_nat(n,b)) : Bool}:
  match up:
    case False{}:
      +low = Word.to_nat(n,a)
      +high = Word.to_nat(n,b)
      +v = Word.to_nat(n,amount)
      Equal.sym(Bool,Nat.is_eq(Nat.add(low,v),high),False{},W.different_reverse(Nat.is_eq(Nat.add(low,v),high),Nat.add(low,v),high,{==},
        N.lt_of_lt_of_le(high,low,Nat.add(low,v),N.lt_of_not_le(low,high,h),N.le_add_right(low,v))))
    case True{}:
      +low = Word.to_nat(n,a)
      +high = Word.to_nat(n,b)
      +v = Word.to_nat(n,amount)
      +d = Word.sub(n,b,a)
      +z = Word.to_nat(n,d)
      sum = Pair.fst({Nat.add(low,z) == high : Nat},{Nat.is_eq(z,0n) == Nat.is_eq(low,high) : Bool},Delta.difference(n,a,b,h))
      %sum : {Cmp.is_eq(Word.cmp(n,amount,d)) == Nat.is_eq(Nat.add(low,v),_) : Bool}
      %Equal.sym(Cmp,Word.cmp(n,amount,d),Nat.cmp(v,z),L.word_cmp_nat(n,amount,d)) : {Cmp.is_eq(_) == Nat.is_eq(Nat.add(low,v),Nat.add(low,z)) : Bool}
      cancel(low,v,z)

def supports(h: S.History) -> Bool:
  match h:
    case S.Conflict{}: False{}
    case _: True{}

def checked(+ok: Bool) -> {supports(Bool.pick(S.History,ok,S.Match{},S.Conflict{})) == ok : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def agrees(+n: Nat, +m: Word(n), +a: Word(n), +b: Word(n)) ->
  {supports(Bool.pick(S.History,S.agrees(n,m,D.delta(n,a,b)),S.Match{},S.Conflict{})) ==
   Nat.is_eq(Nat.add(Word.to_nat(n,a),Word.to_nat(n,m)),Word.to_nat(n,b)) : Bool}:
  +x = Word.to_nat(n,a)
  +y = Word.to_nat(n,b)
  +cmp = Word.cmp(n,a,b)
  +ok = S.agrees(n,m,D.delta(n,a,b))
  Equal.trans(Bool,supports(Bool.pick(S.History,ok,S.Match{},S.Conflict{})),ok,Nat.is_eq(Nat.add(x,Word.to_nat(n,m)),y),
    checked(ok),change(Cmp.is_le(cmp),n,m,a,b,Equal.cong(Cmp,Bool,Cmp.is_le,Nat.cmp(x,y),cmp,
      Equal.sym(Cmp,cmp,Nat.cmp(x,y),L.word_cmp_nat(n,a,b)))))

def balance(+m: M.Octets, +lo: Fee.Field, +hi: Fee.Field, hm: W.word(m), hl: valid(lo), hh: valid(hi)) ->
  {supports(S.history(S.word(m),lo,hi)) == conserved(W.value(m),lo,hi) : Bool}:
  match lo hi:
    case None{} _: {==}
    case Some{_} None{}: {==}
    case Some{a} Some{b}:
      +left = supports(S.history(S.word(m),Some{a},Some{b}))
      %number(a,hl) : {left == Nat.is_eq(Nat.add(_,W.value(m)),W.value(b)) : Bool}
      %number(m,hm) : {left == Nat.is_eq(Nat.add(Word.to_nat(256n,S.word(a)),_),W.value(b)) : Bool}
      %number(b,hh) : {left == Nat.is_eq(Nat.add(Word.to_nat(256n,S.word(a)),Word.to_nat(256n,S.word(m))),_) : Bool}
      agrees(256n,S.word(m),S.word(a),S.word(b))

def accepted(v: S.Verdict) -> Bool:
  match v:
    case S.Complete{}: True{}
    case _: False{}

def back(+v: S.Verdict, h: {accepted(v) == True{} : Bool}) -> {v == S.Complete{} : S.Verdict}:
  match v:
    case S.Complete{}: {==}
    case S.Unknown{}: Empty.absurd({S.Unknown{} == S.Complete{} : S.Verdict},B.false_ne_true()(h))
    case S.Different{}: Empty.absurd({S.Different{} == S.Complete{} : S.Verdict},B.false_ne_true()(h))

def both(+v: S.Verdict, +ok: Bool, +h: {accepted(v) == ok : Bool}) -> iff(v,ok):
  (e => Equal.trans(Bool,ok,accepted(v),True{},Equal.sym(Bool,accepted(v),ok,h),Equal.cong(S.Verdict,Bool,accepted,v,S.Complete{},e)),
   e => back(v,Equal.trans(Bool,accepted(v),ok,True{},h,e)))

def amounts(+i: Cmp, +j: Cmp) -> {accepted(S.amounts(i,j)) == (Cmp.is_eq(i) && Cmp.is_ge(j)) : Bool}:
  match i j:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}

def cases(+i: Cmp, +j: Cmp, +h: S.History, +k: S.History) ->
  {accepted(S.verdict(i,j,h,k)) == ((supports(h) && supports(k)) && (Cmp.is_eq(i) && Cmp.is_ge(j))) : Bool}:
  match h k:
    case S.Conflict{} S.Match{}: {==}
    case S.Conflict{} S.Unavailable{}: {==}
    case S.Conflict{} S.Conflict{}: {==}
    case S.Match{} S.Conflict{}: {==}
    case S.Unavailable{} S.Conflict{}: {==}
    case S.Match{} S.Match{}: amounts(i,j)
    case S.Match{} S.Unavailable{}: amounts(i,j)
    case S.Unavailable{} S.Match{}: amounts(i,j)
    case S.Unavailable{} S.Unavailable{}: amounts(i,j)

def cmp(+a: M.Octets, +b: M.Octets, ha: W.word(a), hb: W.word(b)) ->
  {Word.cmp(256n,S.word(a),S.word(b)) == Nat.cmp(W.value(a),W.value(b)) : Cmp}:
  %number(a,ha) : {Word.cmp(256n,S.word(a),S.word(b)) == Nat.cmp(_,W.value(b)) : Cmp}
  %number(b,hb) : {Word.cmp(256n,S.word(a),S.word(b)) == Nat.cmp(Word.to_nat(256n,S.word(a)),_) : Cmp}
  L.word_cmp_nat(256n,S.word(a),S.word(b))

def exact(x,y,a,b,ib,ia,ob,oa,hx,hy,ha,hb,hib,hia,hob,hoa):
  match a b:
    case None{} None{}: both(S.Unknown{},False{},{==})
    case Some{_} None{}: both(S.Unknown{},False{},{==})
    case None{} Some{_}: both(S.Unknown{},False{},{==})
    case Some{+u} Some{+v}:
      +h = S.history(S.word(u),ia,ib)
      +k = S.history(S.word(v),ob,oa)
      +i = Word.cmp(256n,S.word(u),S.word(x))
      +j = Word.cmp(256n,S.word(v),S.word(y))
      +r = S.verdict(i,j,h,k)
      +p = conserved(W.value(u),ia,ib)
      +q = conserved(W.value(v),ob,oa)
      +eq = Nat.is_eq(W.value(u),W.value(x))
      +ge = Nat.is_le(W.value(y),W.value(v))
      both(r,(p && q) && (eq && ge),
        (%balance(u,ia,ib,ha,hia,hib) : {accepted(r) == ((_ && q) && (eq && ge)) : Bool}
         %balance(v,ob,oa,hb,hob,hoa) : {accepted(r) == ((supports(h) && _) && (eq && ge)) : Bool}
         %cmp(u,x,ha,hx) : {accepted(r) == ((supports(h) && supports(k)) && (Cmp.is_eq(_) && ge)) : Bool}
         %N.is_ge_eq_is_le(W.value(v),W.value(y)) : {accepted(r) == ((supports(h) && supports(k)) && (Cmp.is_eq(i) && _)) : Bool}
         %cmp(v,y,hb,hy) : {accepted(r) == ((supports(h) && supports(k)) && (Cmp.is_eq(i) && Cmp.is_ge(_))) : Bool}
         cases(i,j,h,k)))
