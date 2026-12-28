import Base
import ../evm/intent.bend as I
import ../evm/encode.bend as E
import ../evm/token.bend as T
import ../evm/grant.bend as G
import ./change.bend as Change

type Call is Data:
  Call{network: I.Network, sender: String, target: I.Octets, value: I.Octets, data: I.Octets}

type Payment is Data:
  Native{recipient: I.Octets, value: I.Octets}
  Transfer{contract: I.Octets, recipient: I.Octets, units: I.Octets}
  Approve{contract: I.Octets, spender: I.Octets, units: I.Octets}

type Intent is Data:
  Intent{network: I.Network, sender: String, payment: Payment}

def token(size: Bool,send: Bool,grant: Bool,n: I.Network,s: String,t: I.Octets,to: I.Octets,u: I.Octets) -> Maybe<&2,Intent>:
  match size send grant:
    case True{} True{} _: Some{Intent{n,s,Transfer{t,to,u}}}
    case True{} False{} True{}: Some{Intent{n,s,Approve{t,to,u}}}
    case _ _ _: None{}

def parse(n: I.Network,s: String,t: I.Octets,+d: I.Octets) -> Maybe<&2,Intent>:
  +prefix = List.take(&2,Nat,d,16n)
  +args = List.drop(&2,Nat,d,16n)
  +to = List.take(&2,Nat,args,20n)
  +u = List.drop(&2,Nat,args,20n)
  safe = Bool.not(I.equal_bytes(to,List.replicate(Nat,20n,0n))) && Bool.not(Change.unlimited(u))
  token(Nat.is_eq(List.length(&2,Nat,d),68n),I.equal_bytes(prefix,T.calldata([],[])),I.equal_bytes(prefix,G.calldata([],[])) && safe,n,s,t,to,u)

def normalize(c: Call) -> Maybe<&2,Intent>:
  match c:
    case Call{n,s,t,v,[]}: Some{Intent{n,s,Native{t,v}}}
    case Call{n,s,t,[],h <> rest}: parse(n,s,t,h <> rest)
    case _: None{}

type Fees is Data:
  Fees{nonce: I.Octets, tip: I.Octets, cap: I.Octets, gas: I.Octets}

def packet(i: Intent,fees: Fees) -> I.Octets:
  match i fees:
    case Intent{n,_,Native{to,v}} Fees{nonce,tip,cap,gas}:
      I.preimage(E.native(n,nonce,tip,cap,gas,to,v))
    case Intent{n,_,Transfer{t,to,u}} Fees{nonce,tip,cap,gas}:
      T.raw(T.Payment{n,nonce,tip,cap,gas,t,to,u})
    case Intent{n,_,Approve{t,to,u}} Fees{nonce,tip,cap,gas}:
      G.raw(T.Payment{n,nonce,tip,cap,gas,t,to,u})

def local(raw: I.Octets) -> I.Parse(Fees):
  do Result<&2,&2,String,Fees>:
    body : I.Octets <- I.body(raw)
    chain : I.Field <- I.integer(body,32n)
    +nonce : I.Field <- I.integer(I.rest(chain),8n)
    +tip : I.Field <- I.integer(I.rest(nonce),32n)
    +cap : I.Field <- I.integer(I.rest(tip),32n)
    gas : I.Field <- I.integer(I.rest(cap),8n)
    return Fees{I.bytes(nonce),I.bytes(tip),I.bytes(cap),I.bytes(gas)}
