import Base
import ./change.bend as C
import ./evm-auth-proof.bend as Auth
import ../evm/grant.bend as G
import ../evm/intent.bend as I
import ../evm/token.bend as T
import bend-mathlib@0.8.0.0/bool.bend as B

import ./abi-proof.bend as ABI
import ./abi.bend as A
import ./change-number-proof.bend as V
import ../amount-math.bend as M
import ../amount-proof.bend as D
import ../amount.bend as Amount
import bend-mathlib@0.8.0.0/nat.bend as N

def words(xs: List<&2,I.Octets>) -> Type:
  match xs:
    case Nil{}: Unit
    case x <> rest: V.word(x) & words(rest)

def admitted(xs: List<&2,I.Octets>, start: I.Octets) -> Bool:
  match xs:
    case Nil{}: True{}
    case +x <> rest: C.change(start,x) && admitted(rest,x)

def opposite(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n 1n+_: True{}
    case 1n+_ 0n: True{}
    case _ _: False{}

def alternating(xs: List<&2,I.Octets>, start: Nat, +maximum: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case +x <> rest:
      +n = V.value(x)
      opposite(start,n) && Bool.not(Nat.is_eq(n,maximum)) && alternating(rest,n,maximum)

# "00" is not nonzero; compare decoded 32-byte words, never decimal spellings.
law zero_first:
  for +xs: List<&2,I.Octets>
  for +start: I.Octets
  for valid: words(xs)
  for initial: V.word(start)
  {admitted(xs,start) == alternating(xs,V.value(start),V.value(List.replicate(Nat,32n,255n))) : Bool}

# A short spender can borrow a byte from oversized units and still produce valid calldata.
law signer_roundtrip:
  for +p: T.Payment
  for +bytes: I.Octets
  ({C.encode(p) == Done{bytes} : I.Parse(I.Octets)} ->
    {bytes == G.raw(p) : I.Octets} & {G.prepare(bytes,C.network(p)) == Done{p} : I.Parse(T.Payment)}) &
  ({G.prepare(G.raw(p),C.network(p)) == Done{p} : I.Parse(T.Payment)} -> {C.encode(p) == Done{G.raw(p)} : I.Parse(I.Octets)})

def meaning(r: C.Verdict) -> V.Observation:
  match r:
    case C.Moved{}: V.Moved{}
    case C.Unknown{}: V.Unknown{}
    case C.Set{}: V.Set{}
    case C.Different{s}: V.Different{D.value(s)}
    case C.Failed{s}: V.Failed{D.value(s)}

# A stale head, an orphan or a lower height must never update the saved row, even on failure.
law settlement:
  for +success: Bool
  for +block: String
  for +canonical: String
  for +before: String
  for +after: String
  for +height: I.Octets
  for +head: I.Octets
  for +raw: String
  for +target: I.Octets
  for receipt_height: V.height(height)
  for head_height: V.height(head)
  for requested: V.word(target)
  {meaning(C.verdict(success,block,canonical,before,after,height,head,raw,target)) ==
    V.expected(String.eq(block,canonical),String.eq(before,after),Nat.is_le(V.value(height),V.value(head)),
      success,ABI.reference(raw),V.value(target)) : V.Observation}

def invert(xs: List<&2, I.Octets>) -> Maybe<&2,T.Payment>:
  match xs:
    case [[1n],n,t,c,g,a,s,u]: Some{T.Payment{I.Ethereum{},n,t,c,g,a,s,u}}
    case [[170n,54n,167n],n,t,c,g,a,s,u]: Some{T.Payment{I.Sepolia{},n,t,c,g,a,s,u}}
    case [[3n,230n],n,t,c,g,a,s,u]: Some{T.Payment{I.HyperEVM{},n,t,c,g,a,s,u}}
    case [[3n,231n],n,t,c,g,a,s,u]: Some{T.Payment{I.HyperEVMMainnet{},n,t,c,g,a,s,u}}
    case [[33n, 5n],n,t,c,g,a,s,u]: Some{T.Payment{I.BaseMainnet{},n,t,c,g,a,s,u}}
    case [[1n, 74n, 52n],n,t,c,g,a,s,u]: Some{T.Payment{I.BaseSepolia{},n,t,c,g,a,s,u}}
    case _: None{}

def recover(+p: T.Payment) -> {invert(C.fields(p)) == Some{p} : Maybe<&2,T.Payment>}:
  match p:
    case T.Payment{I.Ethereum{},_,_,_,_,_,_,_}: {==}
    case T.Payment{I.Sepolia{},_,_,_,_,_,_,_}: {==}
    case T.Payment{I.HyperEVM{},_,_,_,_,_,_,_}: {==}
    case T.Payment{I.HyperEVMMainnet{},_,_,_,_,_,_,_}: {==}
    case T.Payment{I.BaseMainnet{},_,_,_,_,_,_,_}: {==}
    case T.Payment{I.BaseSepolia{},_,_,_,_,_,_,_}: {==}

def exact(+a: List<&2,I.Octets>, +b: List<&2,I.Octets>, +h: {C.same(a,b) == True{} : Bool}) -> {a == b : List<&2,I.Octets>}:
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} Con{_,_}: Empty.absurd({a == b : List<&2,I.Octets>},B.false_ne_true()(h))
    case Con{_,_} Nil{}: Empty.absurd({a == b : List<&2,I.Octets>},B.false_ne_true()(h))
    case x <> xs y <> ys:
      +f = I.equal_bytes(x,y)
      +r = C.same(xs,ys)
      %Auth.exact(x,y,B.eq_true_of_and_left(f,r,h)) : {(x <> xs) == (_ <> ys) : List<&2,I.Octets>}
      %exact(xs,ys,B.eq_true_of_and_right(f,r,h)) : {(x <> xs) == (x <> _) : List<&2,I.Octets>}
      {==}

def reflex(+a: List<&2,I.Octets>) -> {C.same(a,a) == True{} : Bool}:
  match a:
    case Nil{}: {==}
    case x <> xs:
      %Equal.sym(Bool,I.equal_bytes(x,x),True{},Auth.refl(x)) : {Bool.and(_,C.same(xs,xs)) == True{} : Bool}
      reflex(xs)

def restore(+p: T.Payment, m: Maybe<&2,T.Payment>) -> T.Payment:
  Maybe.default(&2,T.Payment,m,p)

def identical(+p: T.Payment, +q: T.Payment, h: {C.same(C.fields(p),C.fields(q)) == True{} : Bool}) -> {q == p : T.Payment}:
  %recover(q) : {restore(p,_) == p : T.Payment}
  %recover(p) : {restore(p,invert(C.fields(q))) == restore(p,_) : T.Payment}
  %exact(C.fields(p),C.fields(q),h) : {restore(p,invert(_)) == restore(p,invert(C.fields(p))) : T.Payment}
  {==}

def result(+p: T.Payment, +raw: I.Octets, +bytes: I.Octets, +r: I.Parse(T.Payment)) -> Type:
  {bytes == raw : I.Octets} & {r == Done{p} : I.Parse(T.Payment)}

def success(r: I.Parse(I.Octets)) -> Bool:
  match r:
    case Done{_}: True{}
    case Fail{_}: False{}

def take(r: I.Parse(I.Octets)) -> I.Octets:
  match r:
    case Done{x}: x
    case Fail{_}: []

def accepted(+p: T.Payment, +q: T.Payment, +raw: I.Octets, +bytes: I.Octets, +ok: Bool,
    h: {C.same(C.fields(p),C.fields(q)) == ok : Bool}, out: {C.checked(ok,raw) == Done{bytes} : I.Parse(I.Octets)}) ->
    result(p,raw,bytes,Done{q}):
  match ok:
    case False{}:
      Empty.absurd(result(p,raw,bytes,Done{q}),B.false_ne_true()(Equal.cong(I.Parse(I.Octets),Bool,success,C.checked(False{},raw),Done{bytes},out)))
    case True{}:
      (Equal.sym(I.Octets,raw,bytes,Equal.cong(I.Parse(I.Octets),I.Octets,take,Done{raw},Done{bytes},out)),
       Equal.cong(T.Payment,I.Parse(T.Payment),x => Done{x},q,p,identical(p,q,h)))

def verified(+p: T.Payment, +raw: I.Octets, +bytes: I.Octets, +r: I.Parse(T.Payment),
    h: {C.verify(p,raw,r) == Done{bytes} : I.Parse(I.Octets)}) -> result(p,raw,bytes,r):
  match r:
    case Fail{why}:
      Empty.absurd(result(p,raw,bytes,r),B.false_ne_true()(Equal.cong(I.Parse(I.Octets),Bool,success,Fail{why},Done{bytes},h)))
    case Done{q}: accepted(p,q,raw,bytes,C.same(C.fields(p),C.fields(q)),{==},h)

def forward(+p: T.Payment, +bytes: I.Octets, proof: result(p,G.raw(p),bytes,G.prepare(G.raw(p),C.network(p)))) ->
  {bytes == G.raw(p) : I.Octets} & {G.prepare(bytes,C.network(p)) == Done{p} : I.Parse(T.Payment)}:
  (+eq,ok) = proof
  (eq,(%Equal.sym(I.Octets,bytes,G.raw(p),eq) : {G.prepare(_,C.network(p)) == Done{p} : I.Parse(T.Payment)}; ok))

def backward(+p: T.Payment, h: {G.prepare(G.raw(p),C.network(p)) == Done{p} : I.Parse(T.Payment)}) ->
  {C.encode(p) == Done{G.raw(p)} : I.Parse(I.Octets)}:
  %Equal.sym(I.Parse(T.Payment),G.prepare(G.raw(p),C.network(p)),Done{p},h) : {C.verify(p,G.raw(p),_) == Done{G.raw(p)} : I.Parse(I.Octets)}
  %Equal.sym(Bool,C.same(C.fields(p),C.fields(p)),True{},reflex(C.fields(p))) : {C.checked(_,G.raw(p)) == Done{G.raw(p)} : I.Parse(I.Octets)}
  {==}

def signer_roundtrip(p,bytes):
  (h => forward(p,bytes,verified(p,G.raw(p),bytes,G.prepare(G.raw(p),C.network(p)),h)),h => backward(p,h))

def transition(+a: Nat,+b: Nat,+cap: Bool,+tail: Bool) ->
  {Bool.and(C.decide(Nat.is_eq(a,0n),Nat.is_eq(b,0n),cap),tail) ==
   (opposite(a,b) && Bool.not(cap) && tail) : Bool}:
  match a b cap:
    case 0n 0n True{}: {==}
    case 0n 0n False{}: {==}
    case 0n 1n+_ True{}: {==}
    case 0n 1n+_ False{}: {==}
    case 1n+_ 0n True{}: {==}
    case 1n+_ 0n False{}: {==}
    case 1n+_ 1n+_ True{}: {==}
    case 1n+_ 1n+_ False{}: {==}

def step(+x: I.Octets,+y: I.Octets,+z: I.Octets,+m: I.Octets,+tail: Bool,
    +hx: V.word(x),+hy: V.word(y),+hz: V.word(z),hm: V.word(m),zero: {V.value(z) == 0n : Nat}) ->
  {Bool.and(C.decide(I.equal_bytes(x,z),I.equal_bytes(y,z),I.equal_bytes(y,m)),tail) ==
   (opposite(V.value(x),V.value(y)) && Bool.not(Nat.is_eq(V.value(y),V.value(m))) && tail) : Bool}:
  +a = V.value(x)
  +b = V.value(y)
  +cap = Nat.is_eq(b,V.value(m))
  +theory = opposite(a,b) && Bool.not(cap) && tail
  %Equal.sym(Bool,I.equal_bytes(y,m),cap,V.same(y,m,hy,hm)) :
    {Bool.and(C.decide(I.equal_bytes(x,z),I.equal_bytes(y,z),_),tail) == theory : Bool}
  %Equal.sym(Bool,I.equal_bytes(x,z),Nat.is_eq(a,V.value(z)),V.same(x,z,hx,hz)) :
    {Bool.and(C.decide(_,I.equal_bytes(y,z),cap),tail) == theory : Bool}
  %Equal.sym(Bool,I.equal_bytes(y,z),Nat.is_eq(b,V.value(z)),V.same(y,z,hy,hz)) :
    {Bool.and(C.decide(Nat.is_eq(a,V.value(z)),_,cap),tail) == theory : Bool}
  %Equal.sym(Nat,V.value(z),0n,zero) :
    {Bool.and(C.decide(Nat.is_eq(a,_),Nat.is_eq(b,_),cap),tail) == theory : Bool}
  transition(a,b,cap,tail)

def combine(+x: I.Octets,+y: I.Octets,+z: I.Octets,+m: I.Octets,+tail: Bool,+spec: Bool,
    hx: V.word(x),hy: V.word(y),hz: V.word(z),hm: V.word(m),zero: {V.value(z) == 0n : Nat},ih: {tail == spec : Bool}) ->
  {Bool.and(C.decide(I.equal_bytes(x,z),I.equal_bytes(y,z),I.equal_bytes(y,m)),tail) ==
   (opposite(V.value(x),V.value(y)) && Bool.not(Nat.is_eq(V.value(y),V.value(m))) && spec) : Bool}:
  %ih : {Bool.and(C.decide(I.equal_bytes(x,z),I.equal_bytes(y,z),I.equal_bytes(y,m)),tail) ==
    (opposite(V.value(x),V.value(y)) && Bool.not(Nat.is_eq(V.value(y),V.value(m))) && _) : Bool}
  step(x,y,z,m,tail,hx,hy,hz,hm,zero)

def repeated_size(+n: Nat,+v: Nat) -> {V.len(List.replicate(Nat,n,v)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: Equal.cong(Nat,Nat,x => 1n+x,V.len(List.replicate(Nat,k,v)),k,repeated_size(k,v))

def repeated_valid(+n: Nat,+v: Nat,+h: N.lt(v,256n)) -> V.valid(List.replicate(Nat,n,v)):
  match n:
    case 0n: {==}
    case 1n+k:
      %Equal.sym(Bool,Nat.is_lt(v,256n),True{},h) : {Bool.and(_,V.digits(List.replicate(Nat,k,v))) == True{} : Bool}
      repeated_valid(k,v,h)

def repeated(+v: Nat,h: N.lt(v,256n)) -> V.word(List.replicate(Nat,32n,v)):
  V.full(List.replicate(Nat,32n,v),repeated_valid(32n,v,h),repeated_size(32n,v))

def zero(+n: Nat) -> {V.value(List.replicate(Nat,n,0n)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: zero(k)

def trace(+xs: List<&2,I.Octets>,+start: I.Octets,+m: I.Octets,+bound: {m == List.replicate(Nat,32n,255n) : I.Octets},
    +hm: V.word(m),valid: words(xs),initial: V.word(start)) ->
    {admitted(xs,start) == alternating(xs,V.value(start),V.value(m)) : Bool}:
  match xs:
    case Nil{}: {==}
    case x <> rest:
      (+hx,tail) = valid
      +z = List.replicate(Nat,32n,0n)
      %bound : {Bool.and(C.decide(I.equal_bytes(start,z),I.equal_bytes(x,z),I.equal_bytes(x,_)),admitted(rest,x)) ==
        alternating(x <> rest,V.value(start),V.value(m)) : Bool}
      combine(start,x,z,m,admitted(rest,x),alternating(rest,V.value(x),V.value(m)),
        initial,hx,repeated(0n,{==}),hm,zero(32n),trace(rest,x,m,bound,hm,tail,hx))

def zero_first(xs,start,valid,initial):
  trace(xs,start,List.replicate(Nat,32n,255n),{==},repeated(255n,N.lt_succ_self(255n)),valid,initial)

def width(+n: Nat,xs: Maybe<&2,I.Octets>) -> Type:
  match xs:
    case None{}: Unit
    case Some{bs}: {V.len(bs) == n : Nat}

def pair(+n: Nat,+a: Maybe<&2,Nat>,+b: Maybe<&2,Nat>,+xs: Maybe<&2,I.Octets>,h: width(n,xs)) ->
  width(1n+n,A.pair(a,b,xs)):
  match a b xs:
    case Some{_} Some{_} Some{bs}: Equal.cong(Nat,Nat,v => 1n+v,V.len(bs),n,h)
    case Some{_} Some{_} None{}: Unit{}
    case Some{_} None{} _: Unit{}
    case None{} _ _: Unit{}

def sized(+n: Nat,+s: String) -> width(n,A.word(n,s)):
  match n s:
    case 0n SNil{}: {==}
    case 0n SCon{_,_}: Unit{}
    case 1n+_ SNil{}: Unit{}
    case 1n+_ SCon{_,SNil{}}: Unit{}
    case 1n+k SCon{Chr{a},SCon{Chr{b},t}}:
      pair(k,A.digit(a),A.digit(b),A.word(k,t),sized(k,t))

def prefixed(+ok: Bool,+s: String) -> width(32n,A.prefixed(ok,s)):
  match ok:
    case False{}: Unit{}
    case True{}: sized(32n,s)

def decoded(+ok: Bool,+eq: Bool,+xs: I.Octets,h: {D.value(Amount.decimal(xs)) == Some{V.value(xs)} : Maybe<&2,Nat>}) ->
  {meaning(C.result(ok,eq,xs)) == Bool.pick(V.Observation,ok,
    Bool.pick(V.Observation,eq,V.Set{},V.Different{Some{V.value(xs)}}),V.Failed{Some{V.value(xs)}}) : V.Observation}:
  match ok eq:
    case False{} _: Equal.cong(Maybe<&2,Nat>,V.Observation,v => V.Failed{v},D.value(Amount.decimal(xs)),Some{V.value(xs)},h)
    case True{} False{}: Equal.cong(Maybe<&2,Nat>,V.Observation,v => V.Different{v},D.value(Amount.decimal(xs)),Some{V.value(xs)},h)
    case True{} True{}: {==}

def bounded(+x: I.Octets,+h: V.valid(x)) -> M.bounded(x,256n):
  match x:
    case Nil{}: Unit{}
    case a <> s: (V.low(a,s,h),bounded(s,V.rest(a,s,h)))

def numeric_result(+ok: Bool,+x: I.Octets,+y: I.Octets,h: V.valid(x)) ->
  {meaning(C.result(ok,Nat.is_eq(V.value(x),V.value(y)),x)) == V.expected(True{},True{},True{},ok,Some{Some{V.value(x)}},V.value(y)) : V.Observation}:
  match ok:
    case True{}: decoded(True{},Nat.is_eq(V.value(x),V.value(y)),x,D.decimal(x,bounded(x,h)))
    case False{}: decoded(False{},Nat.is_eq(V.value(x),V.value(y)),x,D.decimal(x,bounded(x,h)))

def verified_word(+ok: Bool,+x: I.Octets,+y: I.Octets,valid: M.bounded(x,256n),size: {V.len(x) == 32n : Nat},target: V.word(y)) ->
  {meaning(C.result(ok,I.equal_bytes(x,y),x)) == V.expected(True{},True{},True{},ok,Some{Some{V.value(x)}},V.value(y)) : V.Observation}:
  +eq = Nat.is_eq(V.value(x),V.value(y))
  +digits = V.bounds(x,valid)
  %Equal.sym(Bool,I.equal_bytes(x,y),eq,V.same(x,y,V.full(x,digits,size),target)) :
    {meaning(C.result(ok,_,x)) == V.expected(True{},True{},True{},ok,Some{Some{V.value(x)}},V.value(y)) : V.Observation}
  numeric_result(ok,x,y,digits)

def stable(+ok: Bool,+xs: Maybe<&2,I.Octets>,+target: I.Octets,h: ABI.valid(xs),size: width(32n,xs),requested: V.word(target)) ->
  {meaning(C.classify(True{},ok,xs,target)) == V.expected(True{},True{},True{},ok,ABI.number(xs,0n),V.value(target)) : V.Observation}:
  match ok xs:
    case True{} None{}: {==}
    case False{} None{}: {==}
    case True{} Some{x}: verified_word(True{},x,target,h,size,requested)
    case False{} Some{x}: verified_word(False{},x,target,h,size,requested)

def compare(+a: Bool,+b: Bool,+c: Bool,+ok: Bool,+xs: Maybe<&2,I.Octets>,+target: I.Octets,h: ABI.valid(xs),size: width(32n,xs),requested: V.word(target)) ->
  {meaning(C.classify(a && b && c,ok,xs,target)) == V.expected(a,b,c,ok,ABI.number(xs,0n),V.value(target)) : V.Observation}:
  match a b c:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: stable(ok,xs,target,h,size,requested)

def evidence(+a: Bool,+b: Bool,+c: Bool,+ok: Bool,+raw: String,+target: I.Octets,
    proof: ABI.valid(A.decode(raw)) & {ABI.number(A.decode(raw),0n) == ABI.reference(raw) : Maybe<&2,Maybe<&2,Nat>>},requested: V.word(target)) ->
  {meaning(C.classify(a && b && c,ok,A.decode(raw),target)) == V.expected(a,b,c,ok,ABI.reference(raw),V.value(target)) : V.Observation}:
  (valid,number) = proof
  %number : {meaning(C.classify(a && b && c,ok,A.decode(raw),target)) == V.expected(a,b,c,ok,_,V.value(target)) : V.Observation}
  compare(a,b,c,ok,A.decode(raw),target,valid,prefixed(String.starts_with(raw,"0x"),String.drop(raw,2n)),requested)

def settlement(success,block,canonical,before,after,height,head,raw,target,receipt_height,head_height,requested):
  +a = String.eq(block,canonical)
  +b = String.eq(before,after)
  +c = I.ordered(C.pad(height),C.pad(head))
  +xs = A.decode(raw)
  %V.heights(height,head,receipt_height,head_height) :
    {meaning(C.classify(a && b && c,success,xs,target)) == V.expected(a,b,_,success,ABI.reference(raw),V.value(target)) : V.Observation}
  evidence(a,b,c,success,raw,target,ABI.word_exact(raw),requested)

