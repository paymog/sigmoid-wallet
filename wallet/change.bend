import Base
import ../evm/grant.bend as G
import ../evm/intent.bend as I
import ../evm/token.bend as T

import ./abi.bend as ABI
import ../amount.bend as Amount

def unlimited(target: I.Octets) -> Bool:
  I.equal_bytes(target,List.replicate(Nat,32n,255n))

def decide(empty: Bool, revoke: Bool, unlimited: Bool) -> Bool:
  match empty revoke unlimited:
    case True{} False{} False{}: True{}
    case False{} True{} False{}: True{}
    case _ _ _: False{}

def change(current: I.Octets, +target: I.Octets) -> Bool:
  +zero = List.replicate(Nat,32n,0n)
  decide(I.equal_bytes(current,zero),I.equal_bytes(target,zero),unlimited(target))

type Verdict is Data:
  Moved{}
  Unknown{}
  Set{}
  Different{actual: String}
  Failed{actual: String}

def result(success: Bool, equal: Bool, actual: I.Octets) -> Verdict:
  match success equal:
    case False{} _: Failed{Amount.decimal(actual)}
    case True{} False{}: Different{Amount.decimal(actual)}
    case True{} True{}: Set{}

def classify(stable: Bool, success: Bool, reply: Maybe<&2,I.Octets>, target: I.Octets) -> Verdict:
  match stable reply:
    case False{} _: Moved{}
    case True{} None{}: Unknown{}
    case True{} Some{+actual}: result(success,I.equal_bytes(actual,target),actual)

def pad(+xs: I.Octets) -> I.Octets:
  n = Nat.sub(32n,List.length(&2,Nat,xs))
  List.append(&2,Nat,List.replicate(Nat,n,0n),xs)

def verdict(success: Bool, block: String, canonical: String, before: String, after: String,
    height: I.Octets, head: I.Octets, raw: String, target: I.Octets) -> Verdict:
  stable = String.eq(block,canonical) && String.eq(before,after) && I.ordered(pad(height),pad(head))
  classify(stable,success,ABI.decode(raw),target)

def network(p: T.Payment) -> I.Network:
  T.Payment{net,_,_,_,_,_,_,_} = p
  net

def fields(p: T.Payment) -> List<&2, I.Octets>:
  T.Payment{net,n,t,c,g,a,s,u} = p
  [I.chain(net),n,t,c,g,a,s,u]

def same(a: List<&2, I.Octets>, b: List<&2, I.Octets>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case x <> xs y <> ys: I.equal_bytes(x,y) && same(xs,ys)
    case _ _: False{}

def checked(ok: Bool, bytes: I.Octets) -> I.Parse(I.Octets):
  match ok:
    case True{}: Done{bytes}
    case False{}: Fail{"Approval does not match the requested fields"}

def verify(p: T.Payment, bytes: I.Octets, decoded: I.Parse(T.Payment)) -> I.Parse(I.Octets):
  match decoded:
    case Fail{why}: Fail{why}
    case Done{q}: checked(same(fields(p),fields(q)),bytes)

def encode(+p: T.Payment) -> I.Parse(I.Octets):
  +bytes = G.raw(p)
  verify(p,bytes,G.prepare(bytes,network(p)))
