import Base
import ./durable-prepare.bend as P
import ./durable.bend as D
import ./durable-proof.bend as C
import ./durable-complete-proof.bend as K
import ./durable-read-proof.bend as R
import ./instruction-proof.bend as I
import ./native-accounts-proof.bend as N
import ./build.bend as B
import ./message.bend as M
import ./policy.bend as S
import ./shape.bend as H
import ../spend/facts.bend as F

def width(+n: Nat, +xs: B.Bytes, ok: {D.octets(n,xs) == True{} : Bool}) -> {List.length(&2,Nat,xs) == n : Nat}:
  match n xs:
    case 0n Nil{}: {==}
    case 0n Con{x,rest}: I.false.elim({List.length(&2,Nat,x <> rest) == 0n : Nat},ok)
    case 1n+k Nil{}: I.false.elim({0n == 1n+k : Nat},ok)
    case 1n+k x <> rest:
      %width(k,rest,I.and.right(Nat.is_lt(x,256n),D.octets(k,rest),ok)) : {1n+List.length(&2,Nat,rest) == 1n+_ : Nat}
      {==}

def sizes(+xs: B.Keys, +seen: B.Keys, +ok: {D.distinct(xs,seen) == True{} : Bool}) -> N.sized(xs):
  match xs:
    case []: Unit{}
    case x <> rest:
      +tail = D.distinct(rest,x <> seen)
      +fresh = Bool.not(M.contains(seen,x))
      (width(32n,x,I.and.left(D.octets(32n,x),fresh,I.and.left(D.octets(32n,x) && fresh,tail,ok))), sizes(rest,x <> seen,I.and.right(D.octets(32n,x) && fresh,tail,ok)))

def widths(+payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, keys: N.sized(D.keys(payer,account,p)), v: R.width(value), amount: {D.amount(p) == True{} : Bool}) -> R.widths(payer,account,value,p):
  match p:
    case D.Sol{_,le}:
      (a,(b,(c,_))) = keys
      ((a,(b,(v,(c,Unit{})))),width(8n,le,amount))
    case D.Spl{_,_,_,_,le,n,_}:
      (a,(b,(c,(d,(e,(f,_)))))) = keys
      ((a,(b,(v,(c,(d,(e,(f,Unit{}))))))),width(8n,le,I.and.left(D.octets(8n,le),Nat.is_lt(n,256n),amount)))

def valid(+payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +ok: {D.valid(payer,account,value,p,b) == True{} : Bool}) -> R.widths(payer,account,value,p):
  +extra = Bool.pick(B.Keys,Nat.is_lt(0n,H.count(b)),[H.compute()],[])
  +keys = D.keys(payer,account,p)
  +a = D.octets(32n,value)
  +m = D.amount(p)
  +d = D.distinct(keys,extra)
  +first = I.and.left(a && m,d,ok)
  widths(payer,account,value,p,sizes(keys,extra,I.and.right(a && m,d,ok)),width(32n,value,I.and.left(a,m,first)),I.and.right(a,m,first))

def cost(a: D.Approved) -> Word(256n):
  D.Approved{_,_,_,_,_,fee,_} = a
  fee

def exact(payer: B.Bytes, account: B.Bytes, value: B.Bytes, p: D.Payment, b: H.Budget, msg: B.Bytes, result: D.Decision) -> Type:
  match result:
    case Fail{_}: Unit
    case Done{a}: {a == D.Approved{payer,account,value,p,b,cost(a),msg} : D.Approved}

def charged(+payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +msg: B.Bytes, ok: Bool, result: S.Decision) ->
    exact(payer,account,value,p,b,msg,Bool.pick(D.Decision,ok,D.accept(result,payer,account,value,p,b,msg),Fail{"Invalid durable Solana transfer, nonce account or value"})):
  match ok result:
    case False{} _: Unit{}
    case True{} Fail{_}: Unit{}
    case True{} Done{S.Accepted{_, F.Facts{_,_,_,_,_,cost},_,_}}: {==}

def checked(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +msg: B.Bytes, ok: Bool) ->
    exact(payer,account,value,p,b,msg,D.confirm(ok,net,payer,account,value,p,b,msg)):
  match ok:
    case False{}: Unit{}
    case True{}: charged(payer,account,value,p,b,msg,True{},D.embedded(net,payer,value,p,b))

def parsed(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +msg: B.Bytes, read: R.parsed(msg,p,b)) ->
    exact(payer,account,value,p,b,msg,D.decide(D.accounts(p),net,payer,account,value,msg)):
  (marked,(budget,payment)) = read
  +xs = List.drop(&2,Nat,D.body(msg),11n)
  %Equal.sym(Bool,D.marked(D.body(msg)),True{},marked) : exact(payer,account,value,p,b,msg,Bool.pick(Unit -> D.Decision,_,_ => D.candidate(D.accounts(p),net,payer,account,value,msg,xs),_ => Fail{"Expected a leading nonce advance"})(Unit{}))
  %Equal.sym(H.Budget,H.budget(xs),b,budget) : exact(payer,account,value,p,b,msg,D.check(net,payer,account,value,D.read(D.accounts(p),msg,D.skip(_,xs)),_,msg))
  %Equal.sym(D.Payment,D.read(D.accounts(p),msg,D.skip(b,xs)),p,payment) : exact(payer,account,value,p,b,msg,D.check(net,payer,account,value,_,b,msg))
  checked(net,payer,account,value,p,b,msg,M.same(msg,D.message(payer,account,value,p,b)) && D.valid(payer,account,value,p,b))

def absurd(-A: Type, e: Empty) -> A:
  match e:

def admitted(+ok: Bool, +net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +a: D.Approved, success: {P.build(ok,net,payer,account,value,p,b) == Done{a} : D.Decision}) ->
    {ok == True{} : Bool} & {D.decide(D.accounts(p),net,payer,account,value,D.message(payer,account,value,p,b)) == Done{a} : D.Decision}:
  match ok:
    case False{}:
      e : Empty = (%success : C.failed(D.Approved,_); Unit{})
      absurd({False{} == True{} : Bool} & {D.decide(D.accounts(p),net,payer,account,value,D.message(payer,account,value,p,b)) == Done{a} : D.Decision},e)
    case True{}: ({==},success)
# A 31-byte key shifts every subsequent field. The builder checks widths before encoding.
law prepared:
  for +net: String
  for +payer: B.Bytes
  for +account: B.Bytes
  for +value: B.Bytes
  for +p: D.Payment
  for +b: H.Budget
  for +a: D.Approved
  for success: {P.prepare(net, payer, account, value, p, b) == Done{a} : D.Decision}
  exs fee: Word(256n)
  {a == D.Approved{payer, account, value, p, b, fee, D.message(payer, account, value, p, b)} : D.Approved} &
  {D.decide(D.accounts(p), net, payer, account, value, D.preimage(a)) == Done{a} : D.Decision} &
  C.committed(net, payer, account, value, D.preimage(a), a)

def agreed(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +a: D.Approved, +accepted: {D.decide(D.accounts(p),net,payer,account,value,D.message(payer,account,value,p,b)) == Done{a} : D.Decision}, +eq: {a == D.Approved{payer,account,value,p,b,cost(a),D.message(payer,account,value,p,b)} : D.Approved}) ->
  &fee: Word(256n) ->
  {a == D.Approved{payer, account, value, p, b, fee, D.message(payer, account, value, p, b)} : D.Approved} &
  {D.decide(D.accounts(p), net, payer, account, value, D.preimage(a)) == Done{a} : D.Decision} &
  C.committed(net, payer, account, value, D.preimage(a), a):
  +fee = cost(a)
  +msg = D.message(payer,account,value,p,b)
  +same = Equal.cong(D.Approved,B.Bytes,x => D.preimage(x),a,D.Approved{payer,account,value,p,b,fee,msg},eq)
  (fee,(eq,(%Equal.sym(B.Bytes,D.preimage(a),msg,same) : {D.decide(D.accounts(p),net,payer,account,value,_) == Done{a} : D.Decision} & C.committed(net,payer,account,value,_,a); (accepted,C.commitment(D.accounts(p),net,payer,account,value,msg,a,accepted)))))

def built(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +a: D.Approved, pair: {D.valid(payer,account,value,p,b) == True{} : Bool} & {D.decide(D.accounts(p),net,payer,account,value,D.message(payer,account,value,p,b)) == Done{a} : D.Decision}) ->
  &fee: Word(256n) ->
  {a == D.Approved{payer, account, value, p, b, fee, D.message(payer, account, value, p, b)} : D.Approved} &
  {D.decide(D.accounts(p), net, payer, account, value, D.preimage(a)) == Done{a} : D.Decision} &
  C.committed(net, payer, account, value, D.preimage(a), a):
  (ok,+accepted) = pair
  +msg = D.message(payer,account,value,p,b)
  agreed(net,payer,account,value,p,b,a,accepted,(%accepted : exact(payer,account,value,p,b,msg,_); parsed(net,payer,account,value,p,b,msg,R.recover(payer,account,value,p,b,valid(payer,account,value,p,b,ok)))))

def prepared(net,payer,account,value,p,b,a,success):
  built(net,payer,account,value,p,b,a,admitted(D.valid(payer,account,value,p,b),net,payer,account,value,p,b,a,success))

law complete:
  for +net: String
  for +payer: B.Bytes
  for +account: B.Bytes
  for +value: B.Bytes
  for +p: D.Payment
  for +b: H.Budget
  for +fee: Word(256n)
  for +ok: {D.valid(payer,account,value,p,b) == True{} : Bool}
  for payable: K.payable(payer,value,p,b,fee)
  {P.prepare(net,payer,account,value,p,b) == Done{D.Approved{payer,account,value,p,b,fee,D.message(payer,account,value,p,b)}} : D.Decision}

def complete(net,payer,account,value,p,b,fee,ok,payable):
  %Equal.sym(Bool,D.valid(payer,account,value,p,b),True{},ok) : {P.build(_,net,payer,account,value,p,b) == Done{D.Approved{payer,account,value,p,b,fee,D.message(payer,account,value,p,b)}} : D.Decision}
  K.complete(net,payer,account,value,p,b,fee,valid(payer,account,value,p,b,ok),ok,payable)
