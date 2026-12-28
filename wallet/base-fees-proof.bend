import Base
import ./base-fees.bend as F
import ./evm-batch.bend as M
import ./evm-budget.bend as B
import ./evm-batch-proof.bend as Q
import ./evm-budget-proof.bend as P
import ../evm/intent.bend as I
import bend-mathlib@0.8.0.0/nat.bend as N

# A 256-bit sum drops a carry when data is 2^256-1 and the operator charges one wei.
law components:
  for +n: Nat
  for +g: Nat
  for +p: I.Octets
  for +d: I.Octets
  for +o: I.Octets
  {P.number(n, F.execution(F.quote(n,g,p,d,o))) == Nat.mul(g,P.number(n,p)) : Nat} &
  {P.number(n, F.total(n,F.quote(n,g,p,d,o))) == Nat.add(Nat.mul(g,P.number(n,p)),Nat.add(P.number(n,d),P.number(n,o))) : Nat}

# With gas fully funded, even one wei of data needs two more wei, not one.
law admission:
  for +n: Nat
  for +q: F.Quote
  for +v: I.Octets
  for +b: I.Octets
  for +c: I.Octets
  for funds: P.bytes(n,b)
  for budget: P.bytes(n,c)
  {F.permitted(n,q,v,b,c) ==
    (Nat.is_le(Nat.add(P.number(n,F.total(n,q)),Nat.add(P.number(n,F.margin(n,q)),P.number(n,v))),P.number(n,b)) &&
     Nat.is_le(P.number(n,F.execution(q)),P.number(n,c))) : Bool}

# Checking each row independently misses the carry when two rows each spend 2^255.
def aggregate(+n: Nat, +e: I.Octets, +d: I.Octets, +o: I.Octets, +x: I.Octets, +y: I.Octets, +z: I.Octets, q: F.Quote) -> Type:
  F.Quote{a,b,c} = q
  {P.number(n,a) == Nat.add(P.number(n,e),P.number(n,x)) : Nat} &
  {P.number(n,b) == Nat.add(P.number(n,d),P.number(n,y)) : Nat} &
  {P.number(n,c) == Nat.add(P.number(n,o),P.number(n,z)) : Nat}

law batch:
  for +n: Nat
  for +e: I.Octets
  for +d: I.Octets
  for +o: I.Octets
  for +x: I.Octets
  for +y: I.Octets
  for +z: I.Octets
  aggregate(n,e,d,o,x,y,z,F.add(n,F.Quote{e,d,o},F.Quote{x,y,z}))

def batch(n,e,d,o,x,y,z):
  (Q.sum(n,e,x),Q.sum(n,d,y),Q.sum(n,o,z))

def product(+n: Nat, +g: Nat, +p: I.Octets) ->
  {P.number(n,F.product(n,g,p)) == Nat.mul(g,P.number(n,p)) : Nat}:
  match n:
    case 0n: N.mul_zero_sym(g)
    case 1n+k:
      +tail = F.product(k,g,B.rest(p))
      +x = B.digit(p)
      +y = P.number(k,B.rest(p))
      %Equal.sym(I.Octets,List.drop(&2,Nat,tail,0n),tail,Q.drop(tail)) :
        {Nat.add(Nat.mul(g,x),Nat.mul(256n,P.number(k,_))) == Nat.mul(g,P.number(1n+k,p)) : Nat}
      %Equal.sym(Nat,P.number(k,tail),Nat.mul(g,y),product(k,g,B.rest(p))) :
        {Nat.add(Nat.mul(g,x),Nat.mul(256n,_)) == Nat.mul(g,P.number(1n+k,p)) : Nat}
      %N.mul_add_sym(g,x,Nat.mul(256n,y)) : {Nat.add(Nat.mul(g,x),Nat.mul(256n,Nat.mul(g,y))) == _ : Nat}
      %N.mul_left_comm(256n,g,y) : {Nat.add(Nat.mul(g,x),Nat.mul(256n,Nat.mul(g,y))) == Nat.add(Nat.mul(g,x),_) : Nat}
      {==}

def components(n,g,p,d,o):
  +e = F.product(n,g,p)
  +a = M.plus(n,d,o)
  +h = product(n,g,p)
  %h : {P.number(n,e) == Nat.mul(g,P.number(n,p)) : Nat} & {P.number(n,M.plus(n,e,a)) == Nat.add(_,Nat.add(P.number(n,d),P.number(n,o))) : Nat}
  %Q.sum(n,d,o) : {P.number(n,e) == Nat.mul(g,P.number(n,p)) : Nat} & {P.number(n,M.plus(n,e,a)) == Nat.add(P.number(n,e),_) : Nat}
  (h,Q.sum(n,e,a))

def due(+n: Nat, +t: I.Octets, +m: I.Octets, +v: I.Octets, +b: I.Octets, h: P.bytes(n,b)) ->
  {B.fits(n,0n,[],M.plus(n,t,M.plus(n,m,v)),b,0n) == Nat.is_le(Nat.add(P.number(n,t),Nat.add(P.number(n,m),P.number(n,v))),P.number(n,b)) : Bool}:
  +a = M.plus(n,m,v)
  +z = M.plus(n,t,a)
  %Q.sum(n,m,v) : {B.fits(n,0n,[],z,b,0n) == Nat.is_le(Nat.add(P.number(n,t),_),P.number(n,b)) : Bool}
  %Q.sum(n,t,a) : {B.fits(n,0n,[],z,b,0n) == Nat.is_le(_,P.number(n,b)) : Bool}
  P.carry(n,0n,[],z,b,0n,h)

def admission(n,q,v,b,c,funds,budget):
  +e = F.execution(q)
  +t = F.total(n,q)
  +m = F.margin(n,q)
  P.both(B.fits(n,0n,[],M.plus(n,t,M.plus(n,m,v)),b,0n),B.fits(n,0n,[],e,c,0n),
    Nat.is_le(Nat.add(P.number(n,t),Nat.add(P.number(n,m),P.number(n,v))),P.number(n,b)),Nat.is_le(P.number(n,e),P.number(n,c)),
    due(n,t,m,v,b,funds),P.carry(n,0n,[],e,c,0n,budget))
