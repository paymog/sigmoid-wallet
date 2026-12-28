import Base
import ./base-receipt.bend as R
import ./base-fees.bend as F
import ./base-fees-proof.bend as Fees
import ./evm-budget-proof.bend as P
import ../evm/intent.bend as I
import ./evm-batch.bend as M
import ./evm-batch-proof.bend as Q
import ./evm-budget.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as BoolProof

def number(+n: Nat, value: R.Field) -> Maybe<&2,Nat>:
  match value:
    case None{}: None{}
    case Some{xs}: Some{P.number(n,xs)}

def sum(+n: Nat, gas: Maybe<&2,Nat>, price: R.Field, data: R.Field, operator: R.Field) -> Maybe<&2,Nat>:
  match gas price data operator:
    case Some{g} Some{p} Some{d} Some{o}:
      Some{Nat.add(Nat.mul(g,P.number(n,p)),Nat.add(P.number(n,d),P.number(n,o)))}
    case _ _ _ _: None{}

def variable(jovian: Bool, product: Nat) -> Nat:
  match jovian:
    case True{}: Nat.mul(product,100n)
    case False{}: Nat.div(product,1000000n)

def charged(+n: Nat, +g: Nat, price: R.Field, data: R.Field, op: Nat) -> Maybe<&2,Nat>:
  match price data:
    case Some{p} Some{d}: Some{Nat.add(Nat.mul(g,P.number(n,p)),Nat.add(P.number(n,d),op))}
    case _ _: None{}

def due(+n: Nat, phase: R.Fork, gas: Maybe<&2,Nat>, price: R.Field, data: R.Field, scalar: R.Field, constant: R.Field) -> Maybe<&2,Nat>:
  match phase gas scalar constant:
    case R.Fjord{} g _ _: sum(n,g,price,data,Some{[]})
    case R.Operator{fixed} Some{+g} Some{s} Some{c}:
      charged(n,g,price,data,Nat.add(variable(fixed,Nat.mul(g,P.number(n,s))),P.number(n,c)))
    case _ _ _ _: None{}

def within(limit: Nat, gas: Maybe<&2,Nat>) -> Type:
  match gas:
    case None{}: Unit
    case Some{+g}: N.lt(0n,g) & N.le(g,limit)

def bound(ok: Bool, +limit: Nat, +g: Nat, +h: {(Nat.is_lt(0n,g) && Nat.is_le(g,limit)) == ok : Bool}) ->
  within(limit,B.bounded(ok,g)):
  match ok:
    case False{}: Unit{}
    case True{}:
      (BoolProof.eq_true_of_and_left(Nat.is_lt(0n,g),Nat.is_le(g,limit),h),
       BoolProof.eq_true_of_and_right(Nat.is_lt(0n,g),Nat.is_le(g,limit),h))

def decoded(bytes: R.Field, +limit: Nat) ->
  within(limit,Maybe.bind(&2,I.Octets,Nat,bytes,x => B.bounded(Nat.is_lt(0n,B.big(x,0n)) && Nat.is_le(B.big(x,0n),limit),B.big(x,0n)))):
  match bytes:
    case None{}: Unit{}
    case Some{xs}:
      +g = B.big(xs,0n)
      bound(Nat.is_lt(0n,g) && Nat.is_le(g,limit),limit,g,{==})

# At 2^24 gas and scalar 2^32-1 even the unscaled product overflows a native Nat.
# Missing is not zero: an absent operator scalar is valid before Isthmus but not after it.
law settled:
  for +mainnet: Bool
  for +time: String
  for +limit: Nat
  for +gas: String
  for +price: String
  for +data: String
  for +scalar: String
  for +constant: String
  within(limit,R.gas_used(gas,limit)) &
  {number(32n,R.fee(mainnet,time,R.gas_used(gas,limit),price,data,scalar,constant)) ==
    due(32n,R.fork(mainnet,R.little(time,16n)),R.gas_used(gas,limit),R.little(price,64n),R.little(data,64n),R.little(scalar,8n),R.little(constant,16n)) : Maybe<&2,Nat>}

def second(-A: Type, -B: Type, pair: A & B) -> B:
  (_,b) = pair
  b

def components(+n: Nat, +gas: Maybe<&2,Nat>, +price: R.Field, +data: R.Field, +operator: R.Field) ->
  {number(n,R.total(n,gas,price,data,operator)) == sum(n,gas,price,data,operator) : Maybe<&2,Nat>}:
  match gas price data operator:
    case None{} _ _ _: {==}
    case Some{_} None{} _ _: {==}
    case Some{_} Some{_} None{} _: {==}
    case Some{_} Some{_} Some{_} None{}: {==}
    case Some{g} Some{p} Some{d} Some{o}:
      h = second({P.number(n,F.execution(F.quote(n,g,p,d,o))) == Nat.mul(g,P.number(n,p)) : Nat},
        {P.number(n,F.total(n,F.quote(n,g,p,d,o))) == Nat.add(Nat.mul(g,P.number(n,p)),Nat.add(P.number(n,d),P.number(n,o))) : Nat},Fees.components(n,g,p,d,o))
      Equal.cong(Nat,Maybe<&2,Nat>,x => Some{x},P.number(n,F.total(n,F.quote(n,g,p,d,o))),Nat.add(Nat.mul(g,P.number(n,p)),Nat.add(P.number(n,d),P.number(n,o))),h)

def missing(+n: Nat, +gas: Maybe<&2,Nat>, +price: R.Field, +data: R.Field) ->
  {number(n,R.total(n,gas,price,data,None{})) == None{} : Maybe<&2,Nat>}:
  match gas price data:
    case None{} _ _: {==}
    case Some{_} None{} _: {==}
    case Some{_} Some{_} None{}: {==}
    case Some{_} Some{_} Some{_}: {==}

def split(+x: Nat, +y: Nat, +d: Nat) ->
  {Nat.add(Nat.add(x,Nat.mul(256n,Nat.mod(y,d))),Nat.mul(d,Nat.mul(256n,Nat.div(y,d)))) == Nat.add(x,Nat.mul(256n,y)) : Nat}:
  +r = Nat.mod(y,d)
  +q = Nat.div(y,d)
  +a = Nat.mul(256n,r)
  +b = Nat.mul(256n,Nat.mul(d,q))
  %N.mul_left_comm(256n,d,q) : {Nat.add(Nat.add(x,a),_) == Nat.add(x,Nat.mul(256n,y)) : Nat}
  %N.add_assoc_sym(x,a,b) : {_ == Nat.add(x,Nat.mul(256n,y)) : Nat}
  %N.mul_add(256n,r,Nat.mul(d,q)) : {Nat.add(x,_) == Nat.add(x,Nat.mul(256n,y)) : Nat}
  %N.add_comm(Nat.mul(d,q),r) : {Nat.add(x,Nat.mul(256n,_)) == Nat.add(x,Nat.mul(256n,y)) : Nat}
  Equal.cong(Nat,Nat,z => Nat.add(x,Nat.mul(256n,z)),Nat.add(Nat.mul(d,q),r),y,N.div_add_mod(y,d))

def divided(n: Nat, +d: Nat, +y: Nat, high: R.Division) -> Type:
  R.Division{q,r} = high
  {P.number(n,q) == Nat.div(y,d) : Nat} & {r == Nat.mod(y,d) : Nat}

def next(+n: Nat, +k: Nat, +x: Nat, +y: Nat, +high: R.Division, h: divided(n,1n+k,y,high)) ->
  divided(1n+n,1n+k,Nat.add(x,Nat.mul(256n,y)),R.step(1n+k,x,high)):
  match high:
    case R.Division{q,r}:
      (hq,hr) = h
      +d : Nat = 1n+k
      +a = Nat.add(x,Nat.mul(256n,Nat.mod(y,d)))
      +b = Nat.mul(256n,Nat.div(y,d))
      +total = Nat.add(x,Nat.mul(256n,y))
      %Equal.sym(Nat,r,Nat.mod(y,d),hr) : divided(1n+n,d,total,R.step(d,x,R.Division{q,_}))
      %Equal.sym(I.Octets,List.drop(&2,Nat,q,0n),q,Q.drop(q)) :
        {Nat.add(Nat.div(a,d),Nat.mul(256n,P.number(n,_))) == Nat.div(total,d) : Nat} & {Nat.mod(a,d) == Nat.mod(total,d) : Nat}
      %Equal.sym(Nat,P.number(n,q),Nat.div(y,d),hq) :
        {Nat.add(Nat.div(a,d),Nat.mul(256n,_)) == Nat.div(total,d) : Nat} & {Nat.mod(a,d) == Nat.mod(total,d) : Nat}
      %split(x,y,d) : {Nat.add(Nat.div(a,d),b) == Nat.div(_,d) : Nat} & {Nat.mod(a,d) == Nat.mod(_,d) : Nat}
      %N.mul_comm(b,d) : {Nat.add(Nat.div(a,d),b) == Nat.div(Nat.add(a,Nat.mul(d,b)),d) : Nat} & {Nat.mod(a,d) == Nat.mod(Nat.add(a,_),d) : Nat}
      (N.add_mul_div_left_sym(a,b,k),N.add_mul_mod_self_right_sym(a,d,b))

def division(+n: Nat, +k: Nat, +xs: I.Octets) ->
  divided(n,1n+k,P.number(n,xs),R.divide(n,1n+k,xs)):
  match n:
    case 0n: ({==},{==})
    case 1n+m: next(m,k,B.digit(xs),P.number(m,B.rest(xs)),R.divide(m,1n+k,B.rest(xs)),division(m,k,B.rest(xs)))

def quotient(+n: Nat, +d: Nat, +y: Nat, +high: R.Division, h: divided(n,d,y,high)) ->
  {P.number(n,R.quotient(high)) == Nat.div(y,d) : Nat}:
  match high:
    case R.Division{_,_}:
      (q,_) = h
      q

def divide(+n: Nat, +d: Nat, +p: I.Octets, positive: N.lt(0n,d)) ->
  {P.number(n,R.quotient(R.divide(n,d,p))) == Nat.div(P.number(n,p),d) : Nat}:
  match d:
    case 0n: Empty.absurd({P.number(n,R.quotient(R.divide(n,0n,p))) == Nat.div(P.number(n,p),0n) : Nat},BoolProof.false_ne_true()(positive))
    case 1n+k: quotient(n,1n+k,P.number(n,p),R.divide(n,1n+k,p),division(n,k,p))

def scale(+n: Nat, +fixed: Bool, +p: I.Octets) ->
  {P.number(n,R.scale(n,fixed,p)) == variable(fixed,P.number(n,p)) : Nat}:
  match fixed:
    case True{}:
      %N.mul_comm(100n,P.number(n,p)) : {P.number(n,R.scale(n,True{},p)) == _ : Nat}
      Fees.product(n,100n,p)
    case False{}: divide(n,1000000n,p,{==})

def scaled(+n: Nat, +fixed: Bool, +g: Nat, +s: I.Octets, +c: I.Octets) ->
  {P.number(n,R.scaled(n,fixed,g,s,c)) == Nat.add(variable(fixed,Nat.mul(g,P.number(n,s))),P.number(n,c)) : Nat}:
  +p = F.product(n,g,s)
  +o = R.scale(n,fixed,p)
  %Fees.product(n,g,s) : {P.number(n,M.plus(n,o,c)) == Nat.add(variable(fixed,_),P.number(n,c)) : Nat}
  %scale(n,fixed,p) : {P.number(n,M.plus(n,o,c)) == Nat.add(_,P.number(n,c)) : Nat}
  Q.sum(n,o,c)

def active(+n: Nat, +fixed: Bool, +g: Nat, +price: R.Field, +data: R.Field, +s: I.Octets, +c: I.Octets) ->
  {number(n,R.total(n,Some{g},price,data,Some{R.scaled(n,fixed,g,s,c)})) == due(n,R.Operator{fixed},Some{g},price,data,Some{s},Some{c}) : Maybe<&2,Nat>}:
  match price data:
    case None{} _: {==}
    case Some{_} None{}: {==}
    case Some{p} Some{d}:
      +o = R.scaled(n,fixed,g,s,c)
      %scaled(n,fixed,g,s,c) : {number(n,R.total(n,Some{g},Some{p},Some{d},Some{o})) == Some{Nat.add(Nat.mul(g,P.number(n,p)),Nat.add(P.number(n,d),_))} : Maybe<&2,Nat>}
      components(n,Some{g},Some{p},Some{d},Some{o})

def charge(+n: Nat, +phase: R.Fork, +gas: Maybe<&2,Nat>, +price: R.Field, +data: R.Field, +scalar: R.Field, +constant: R.Field) ->
  {number(n,R.total(n,gas,price,data,R.operator(n,phase,gas,scalar,constant))) == due(n,phase,gas,price,data,scalar,constant) : Maybe<&2,Nat>}:
  match phase gas scalar constant:
    case R.Unknown{} _ _ _: missing(n,gas,price,data)
    case R.Fjord{} _ _ _: components(n,gas,price,data,Some{[]})
    case R.Operator{_} None{} _ _: {==}
    case R.Operator{_} Some{g} None{} _: missing(n,Some{g},price,data)
    case R.Operator{_} Some{g} Some{_} None{}: missing(n,Some{g},price,data)
    case R.Operator{fixed} Some{g} Some{s} Some{c}: active(n,fixed,g,price,data,s,c)

def settled(mainnet,time,limit,gas,price,data,scalar,constant):
  (decoded(R.quantity(gas,8n),limit),
   charge(32n,R.fork(mainnet,R.little(time,16n)),R.gas_used(gas,limit),R.little(price,64n),R.little(data,64n),R.little(scalar,8n),R.little(constant,16n)))

