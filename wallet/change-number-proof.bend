import Base
import ./change.bend as C
import ../amount-math.bend as M
import ../evm/intent.bend as I
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def len(xs: I.Octets) -> Nat:
  List.length(&2,Nat,xs)

def value(xs: I.Octets) -> Nat:
  M.big(xs,256n,0n)

def digits(xs: I.Octets) -> Bool:
  match xs:
    case Nil{}: True{}
    case x <> rest: Nat.is_lt(x,256n) && digits(rest)

def valid(xs: I.Octets) -> Data:
  {digits(xs) == True{} : Bool}

def word(+xs: I.Octets) -> Data:
  {Bool.and(digits(xs),Nat.is_eq(len(xs),32n)) == True{} : Bool}

def height(+xs: I.Octets) -> Data:
  {Bool.and(digits(xs),Nat.is_le(len(xs),32n)) == True{} : Bool}

def bounds(+xs: I.Octets,h: M.bounded(xs,256n)) -> valid(xs):
  match xs:
    case Nil{}: {==}
    case x <> rest:
      (a,b) = h
      %Equal.sym(Bool,Nat.is_lt(x,256n),True{},a) : {Bool.and(_,digits(rest)) == True{} : Bool}
      bounds(rest,b)

def width(+xs: I.Octets,h: word(xs)) -> {len(xs) == 32n : Nat}:
  N.eq_of_is_eq(len(xs),32n,B.eq_true_of_and_right(digits(xs),Nat.is_eq(len(xs),32n),h))

def bytes(+xs: I.Octets,h: word(xs)) -> valid(xs):
  B.eq_true_of_and_left(digits(xs),Nat.is_eq(len(xs),32n),h)

def low(+x: Nat,+xs: I.Octets,h: valid(x <> xs)) -> N.lt(x,256n):
  B.eq_true_of_and_left(Nat.is_lt(x,256n),digits(xs),h)

def rest(+x: Nat,+xs: I.Octets,h: valid(x <> xs)) -> valid(xs):
  B.eq_true_of_and_right(Nat.is_lt(x,256n),digits(xs),h)

def push(a: Nat,x: Nat) -> Nat:
  Nat.add(Nat.mul(256n,a),x)

def grow(+a: Nat,+b: Nat,+x: Nat,+y: Nat,h: N.lt(a,b),small: N.lt(x,256n)) -> N.lt(push(a,x),push(b,y)):
  +p = Nat.mul(256n,a)
  +q = Nat.mul(256n,b)
  +step : N.lt(push(a,x),Nat.mul(256n,1n+a)) = (
    %N.mul_succ_sym(256n,a) : N.lt(push(a,x),_)
    N.add_lt_add_left(x,256n,p,small))
  N.lt_of_lt_of_le(push(a,x),Nat.mul(256n,1n+a),push(b,y),step,
    N.le_trans(Nat.mul(256n,1n+a),q,push(b,y),N.mul_le_mul_left(1n+a,b,256n,N.succ_le_of_lt(a,b,h)),N.le_add_right(q,y)))

# At equal widths no remaining suffix can undo a strict prefix comparison.
def strict(+xs: I.Octets,+ys: I.Octets,+a: Nat,+b: Nat,sz: {len(xs) == len(ys) : Nat},+hx: valid(xs),h: N.lt(a,b)) ->
  N.lt(M.big(xs,256n,a),M.big(ys,256n,b)):
  match xs ys:
    case Nil{} Nil{}: h
    case Nil{} y <> t: Empty.absurd(N.lt(a,M.big(ys,256n,b)),N.zero_ne_succ(len(t))(sz))
    case x <> s Nil{}: Empty.absurd(N.lt(M.big(xs,256n,a),b),N.succ_ne_zero(len(s))(sz))
    case x <> s y <> t:
      strict(s,t,push(a,x),push(b,y),N.succ_inj(len(s),len(t),sz),rest(x,s,hx),grow(a,b,x,y,h,low(x,s,hx)))

def different(ok: Bool,+a: Nat,+b: Nat,e: {Nat.is_eq(a,b) == ok : Bool},h: N.lt(a,b)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match ok:
    case False{}: e
    case True{}:
      Empty.absurd({Nat.is_eq(a,b) == False{} : Bool},N.lt_irrefl(b)((%N.eq_of_is_eq(a,b,e) : N.lt(_,b);h)))

def different_reverse(ok: Bool,+a: Nat,+b: Nat,e: {Nat.is_eq(a,b) == ok : Bool},h: N.lt(b,a)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match ok:
    case False{}: e
    case True{}:
      Empty.absurd({Nat.is_eq(a,b) == False{} : Bool},N.lt_irrefl(b)((%N.eq_of_is_eq(a,b,e) : N.lt(b,_);h)))

def neq(+a: Nat,+b: Nat,+h: N.lt(a,b)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  different(Nat.is_eq(a,b),a,b,{==},h)

def comparisons(+xs: I.Octets,+ys: I.Octets,+a: Nat) -> Type:
  +x = M.big(xs,256n,a)
  +y = M.big(ys,256n,a)
  {I.ordered_lex(xs,ys) == Nat.is_le(x,y) : Bool} & {I.equal_bytes(xs,ys) == Nat.is_eq(x,y) : Bool}

def first(+x: Nat,+s: I.Octets,+y: Nat,+t: I.Octets,+a: Nat,+h: N.lt(x,y),sz: {len(s) == len(t) : Nat},hs: valid(s)) ->
  comparisons(x <> s,y <> t,a):
  +u = M.big(s,256n,push(a,x))
  +v = M.big(t,256n,push(a,y))
  +lt = strict(s,t,push(a,x),push(a,y),sz,hs,N.add_lt_add_left(x,y,Nat.mul(256n,a),h))
  ((%Equal.sym(Bool,Nat.is_lt(x,y),True{},h) : {Bool.or(_,Bool.and(Nat.is_eq(x,y),I.ordered_lex(s,t))) == Nat.is_le(u,v) : Bool}
    Equal.sym(Bool,Nat.is_le(u,v),True{},N.le_of_lt(u,v,lt))),
   (%Equal.sym(Bool,Nat.is_eq(x,y),False{},neq(x,y,h)) : {Bool.and(_,I.equal_bytes(s,t)) == Nat.is_eq(u,v) : Bool}
    Equal.sym(Bool,Nat.is_eq(u,v),False{},neq(u,v,lt))))

def last(+x: Nat,+s: I.Octets,+y: Nat,+t: I.Octets,+a: Nat,+h: N.lt(y,x),sz: {len(s) == len(t) : Nat},ht: valid(t)) ->
  comparisons(x <> s,y <> t,a):
  +u = M.big(s,256n,push(a,x))
  +v = M.big(t,256n,push(a,y))
  +lt = strict(t,s,push(a,y),push(a,x),Equal.sym(Nat,len(s),len(t),sz),ht,N.add_lt_add_left(y,x,Nat.mul(256n,a),h))
  +ne = different_reverse(Nat.is_eq(x,y),x,y,{==},h)
  ((%Equal.sym(Bool,Nat.is_lt(x,y),False{},N.not_lt_of_le(y,x,N.le_of_lt(y,x,h))) : {Bool.or(_,Bool.and(Nat.is_eq(x,y),I.ordered_lex(s,t))) == Nat.is_le(u,v) : Bool}
    %Equal.sym(Bool,Nat.is_eq(x,y),False{},ne) : {Bool.and(_,I.ordered_lex(s,t)) == Nat.is_le(u,v) : Bool}
    Equal.sym(Bool,Nat.is_le(u,v),False{},N.not_le_of_lt(v,u,lt))),
   (%Equal.sym(Bool,Nat.is_eq(x,y),False{},ne) : {Bool.and(_,I.equal_bytes(s,t)) == Nat.is_eq(u,v) : Bool}
    Equal.sym(Bool,Nat.is_eq(u,v),False{},different_reverse(Nat.is_eq(u,v),u,v,{==},lt))))

def equal(+x: Nat,+s: I.Octets,+t: I.Octets,+a: Nat,tail: comparisons(s,t,push(a,x))) -> comparisons(x <> s,x <> t,a):
  (le,eq) = tail
  +u = M.big(s,256n,push(a,x))
  +v = M.big(t,256n,push(a,x))
  ((%Equal.sym(Bool,Nat.is_lt(x,x),False{},N.not_lt_of_le(x,x,N.le_refl(x))) : {Bool.or(_,Bool.and(Nat.is_eq(x,x),I.ordered_lex(s,t))) == Nat.is_le(u,v) : Bool}
    %N.is_eq_refl_sym(x) : {Bool.and(_,I.ordered_lex(s,t)) == Nat.is_le(u,v) : Bool}; le),
   (%N.is_eq_refl_sym(x) : {Bool.and(_,I.equal_bytes(s,t)) == Nat.is_eq(u,v) : Bool}; eq))

def compare(+x: Nat,+s: I.Octets,+y: Nat,+t: I.Octets,+a: Nat,+sz: {len(s) == len(t) : Nat},hs: valid(s),ht: valid(t),
    lt: Bool,gt: Bool,h: {Nat.is_lt(x,y) == lt : Bool},k: {Nat.is_lt(y,x) == gt : Bool},tail: comparisons(s,t,push(a,x))) -> comparisons(x <> s,y <> t,a):
  match lt gt:
    case True{} _: first(x,s,y,t,a,h,sz,hs)
    case False{} True{}: last(x,s,y,t,a,k,sz,ht)
    case False{} False{}:
      %N.le_antisymm(x,y,N.le_of_not_lt(y,x,k),N.le_of_not_lt(x,y,h)) : comparisons(x <> s,_ <> t,a)
      equal(x,s,t,a,tail)

def numeric(+xs: I.Octets,+ys: I.Octets,+a: Nat,sz: {len(xs) == len(ys) : Nat},+hx: valid(xs),+hy: valid(ys)) -> comparisons(xs,ys,a):
  match xs ys:
    case Nil{} Nil{}: (Equal.sym(Bool,Nat.is_le(a,a),True{},N.le_refl(a)),N.is_eq_refl_sym(a))
    case Nil{} y <> t: Empty.absurd(comparisons(xs,ys,a),N.zero_ne_succ(len(t))(sz))
    case x <> s Nil{}: Empty.absurd(comparisons(xs,ys,a),N.succ_ne_zero(len(s))(sz))
    case x <> s y <> t:
      +size = N.succ_inj(len(s),len(t),sz)
      +hs = rest(x,s,hx)
      +ht = rest(y,t,hy)
      compare(x,s,y,t,a,size,hs,ht,Nat.is_lt(x,y),Nat.is_lt(y,x),{==},{==},numeric(s,t,push(a,x),size,hs,ht))

def same(+x: I.Octets,+y: I.Octets,+hx: word(x),+hy: word(y)) -> {I.equal_bytes(x,y) == Nat.is_eq(value(x),value(y)) : Bool}:
  +sz = Equal.trans(Nat,len(x),32n,len(y),width(x,hx),Equal.sym(Nat,len(y),32n,width(y,hy)))
  Pair.snd({I.ordered_lex(x,y) == Nat.is_le(value(x),value(y)) : Bool},{I.equal_bytes(x,y) == Nat.is_eq(value(x),value(y)) : Bool},numeric(x,y,0n,sz,bytes(x,hx),bytes(y,hy)))

def ordered(+x: I.Octets,+y: I.Octets,+hx: word(x),+hy: word(y)) -> {I.ordered(x,y) == Nat.is_le(value(x),value(y)) : Bool}:
  +sz = Equal.trans(Nat,len(x),32n,len(y),width(x,hx),Equal.sym(Nat,len(y),32n,width(y,hy)))
  %sz : {Bool.or(Nat.is_lt(len(x),_),Bool.and(Nat.is_eq(len(x),_),I.ordered_lex(x,y))) == Nat.is_le(value(x),value(y)) : Bool}
  %Equal.sym(Bool,Nat.is_lt(len(x),len(x)),False{},N.not_lt_of_le(len(x),len(x),N.le_refl(len(x)))) :
    {Bool.or(_,Bool.and(Nat.is_eq(len(x),len(x)),I.ordered_lex(x,y))) == Nat.is_le(value(x),value(y)) : Bool}
  %N.is_eq_refl_sym(len(x)) : {Bool.and(_,I.ordered_lex(x,y)) == Nat.is_le(value(x),value(y)) : Bool}
  Pair.fst({I.ordered_lex(x,y) == Nat.is_le(value(x),value(y)) : Bool},{I.equal_bytes(x,y) == Nat.is_eq(value(x),value(y)) : Bool},numeric(x,y,0n,sz,bytes(x,hx),bytes(y,hy)))

def zeros(n: Nat,x: I.Octets) -> I.Octets:
  List.append(&2,Nat,List.replicate(Nat,n,0n),x)

def zero_size(+n: Nat,+x: I.Octets) -> {len(zeros(n,x)) == Nat.add(n,len(x)) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: Equal.cong(Nat,Nat,z => 1n+z,len(zeros(k,x)),Nat.add(k,len(x)),zero_size(k,x))

def zero_value(+n: Nat,+x: I.Octets) -> {value(zeros(n,x)) == value(x) : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: zero_value(k,x)

def zero_valid(+n: Nat,+x: I.Octets,h: valid(x)) -> valid(zeros(n,x)):
  match n:
    case 0n: h
    case 1n+k: zero_valid(k,x,h)

def full(+x: I.Octets,h: valid(x),sz: {len(x) == 32n : Nat}) -> word(x):
  %Equal.sym(Bool,digits(x),True{},h) : {Bool.and(_,Nat.is_eq(len(x),32n)) == True{} : Bool}
  %Equal.sym(Nat,len(x),32n,sz) : {Nat.is_eq(_,32n) == True{} : Bool}
  {==}

def padded(+x: I.Octets,+h: height(x)) -> word(C.pad(x)):
  +n = len(x)
  +k = Nat.sub(32n,n)
  valid_x = B.eq_true_of_and_left(digits(x),Nat.is_le(n,32n),h)
  size = B.eq_true_of_and_right(digits(x),Nat.is_le(n,32n),h)
  full(C.pad(x),zero_valid(k,x,valid_x),Equal.trans(Nat,len(C.pad(x)),Nat.add(k,n),32n,zero_size(k,x),N.sub_add_cancel(32n,n,size)))

def heights(+x: I.Octets,+y: I.Octets,hx: height(x),hy: height(y)) ->
  {I.ordered(C.pad(x),C.pad(y)) == Nat.is_le(value(x),value(y)) : Bool}:
  %zero_value(Nat.sub(32n,len(x)),x) : {I.ordered(C.pad(x),C.pad(y)) == Nat.is_le(_,value(y)) : Bool}
  %zero_value(Nat.sub(32n,len(y)),y) : {I.ordered(C.pad(x),C.pad(y)) == Nat.is_le(value(C.pad(x)),_) : Bool}
  ordered(C.pad(x),C.pad(y),padded(x,hx),padded(y,hy))

type Observation is Data:
  Moved{}
  Unknown{}
  Set{}
  Different{actual: Maybe<&2,Nat>}
  Failed{actual: Maybe<&2,Nat>}

def read(success: Bool,reply: Maybe<&2,Maybe<&2,Nat>>,target: Nat) -> Observation:
  match success reply:
    case _ None{}: Unknown{}
    case _ Some{None{}}: Unknown{}
    case False{} Some{Some{x}}: Failed{Some{x}}
    case True{} Some{Some{+x}}: Bool.pick(Observation,Nat.is_eq(x,target),Set{},Different{Some{x}})

def expected(block: Bool,head: Bool,included: Bool,success: Bool,reply: Maybe<&2,Maybe<&2,Nat>>,target: Nat) -> Observation:
  match block head included:
    case False{} _ _: Moved{}
    case True{} False{} _: Moved{}
    case True{} True{} False{}: Moved{}
    case True{} True{} True{}: read(success,reply,target)
