import Base
import ./connect-call.bend as C
import ../evm/intent.bend as I
import ../evm/token.bend as T
import ../evm/grant.bend as G
import ../evm/encode.bend as E
import ../evm/wire.bend as W
import ../evm/parse-proof.bend as P
import ./evm-auth-proof.bend as A

def rebuilt(i: Maybe<&2,C.Intent>) -> Maybe<&2,C.Call>:
  match i:
    case None{}: None{}
    case Some{C.Intent{n,s,C.Native{to,v}}}: Some{C.Call{n,s,to,v,[]}}
    case Some{C.Intent{n,s,C.Transfer{token,to,u}}}: Some{C.Call{n,s,token,[],T.calldata(to,u)}}
    case Some{C.Intent{n,s,C.Approve{token,to,u}}}: Some{C.Call{n,s,token,[],G.calldata(to,u)}}

def transfer() -> I.Octets:
  [169n,5n,156n,187n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n]

def approve() -> I.Octets:
  [9n,94n,167n,179n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n]

def permitted(+d: I.Octets) -> Bool:
  +prefix = List.take(&2,Nat,d,16n)
  who = List.take(&2,Nat,List.drop(&2,Nat,d,16n),20n)
  amount = List.drop(&2,Nat,List.drop(&2,Nat,d,16n),20n)
  bounded = Bool.not(I.equal_bytes(who,List.replicate(Nat,20n,0n))) && Bool.not(I.equal_bytes(amount,List.replicate(Nat,32n,255n)))
  Nat.is_eq(List.length(&2,Nat,d),68n) && (I.equal_bytes(prefix,transfer()) || (I.equal_bytes(prefix,approve()) && bounded))

def requested(+c: C.Call) -> Maybe<&2,C.Call>:
  match c:
    case C.Call{_,_,_,_,[]}: Some{c}
    case C.Call{_,_,_,[],h <> t}: Bool.pick(Maybe<&2,C.Call>,permitted(h <> t),Some{c},None{})
    case _: None{}

def prefix(+d: I.Octets) -> I.Octets: List.take(&2,Nat,d,16n)
def args(d: I.Octets) -> I.Octets: List.drop(&2,Nat,d,16n)
def who(d: I.Octets) -> I.Octets: List.take(&2,Nat,args(d),20n)
def units(d: I.Octets) -> I.Octets: List.drop(&2,Nat,args(d),20n)
def join(x: I.Octets,y: I.Octets) -> I.Octets: List.append(&2,Nat,x,y)

def restore(+d: I.Octets,+p: I.Octets,h: {I.equal_bytes(prefix(d),p) == True{} : Bool}) ->
    {join(p,join(who(d),units(d))) == d : I.Octets}:
  %A.exact(prefix(d),p,h) : {join(_,join(who(d),units(d))) == d : I.Octets}
  Equal.trans(I.Octets,join(prefix(d),join(who(d),units(d))),join(prefix(d),args(d)),d,
    Equal.cong(I.Octets,I.Octets,x => join(prefix(d),x),join(who(d),units(d)),args(d),P.join_at(args(d),20n)),P.join_at(d,16n))

def cases(+size: Bool,+send: Bool,+grant: Bool,+safe: Bool,+n: I.Network,+s: String,+t: I.Octets,+d: I.Octets,
    a: {I.equal_bytes(prefix(d),transfer()) == send : Bool},b: {I.equal_bytes(prefix(d),approve()) == grant : Bool}) ->
    {rebuilt(C.token(size,send,grant && safe,n,s,t,who(d),units(d))) ==
     Bool.pick(Maybe<&2,C.Call>,size && (send || (grant && safe)),Some{C.Call{n,s,t,[],d}},None{}) : Maybe<&2,C.Call>}:
  match size send grant safe:
    case False{} _ _ _: {==}
    case True{} True{} _ _:
      Equal.cong(I.Octets,Maybe<&2,C.Call>,x => Some{C.Call{n,s,t,[],x}},join(transfer(),join(who(d),units(d))),d,restore(d,transfer(),a))
    case True{} False{} True{} True{}:
      Equal.cong(I.Octets,Maybe<&2,C.Call>,x => Some{C.Call{n,s,t,[],x}},join(approve(),join(who(d),units(d))),d,restore(d,approve(),b))
    case True{} False{} True{} False{}: {==}
    case True{} False{} False{} _: {==}

# Selector alone accepts dirty padding and extra bytes. Dropping a nonzero value changes the call.
# Zero revokes, 2^256-1 is unlimited only for approval, and 2^128 must keep its high byte.
law same_call:
  for +c: C.Call
  {rebuilt(C.normalize(c)) == requested(c) : Maybe<&2,C.Call>}

def same_call(c):
  match c:
    case C.Call{_,_,_,[],[]}: {==}
    case C.Call{_,_,_,_ <> _,[]}: {==}
    case C.Call{n,s,t,[],h <> rest}:
      +d : I.Octets = h <> rest
      safe = Bool.not(I.equal_bytes(who(d),List.replicate(Nat,20n,0n))) && Bool.not(I.equal_bytes(units(d),List.replicate(Nat,32n,255n)))
      cases(Nat.is_eq(List.length(&2,Nat,d),68n),I.equal_bytes(prefix(d),transfer()),I.equal_bytes(prefix(d),approve()),safe,n,s,t,d,{==},{==})
    case C.Call{_,_,_,_ <> _,_ <> _}: {==}

# Empty data is a single RLP byte. The only admitted nonempty data is exactly 68 bytes.
def suffix(d: I.Octets) -> I.Octets:
  match d:
    case []: [128n,192n]
    case h <> rest: 184n <> 68n <> h <> List.append(&2,Nat,rest,[192n])

def supplied(c: Maybe<&2,C.Call>,fees: C.Fees) -> Maybe<&2,I.Octets>:
  match c:
    case None{}: None{}
    case Some{C.Call{net,_,target,v,d}}:
      C.Fees{nonce,tip,cap,gas} = fees
      tail = E.addr_then(target,E.int_then(v,suffix(d)))
      Some{W.packet(E.int_then(I.chain(net),E.int_then(nonce,E.int_then(tip,E.int_then(cap,E.int_then(gas,tail))))))}

def encoded(i: Maybe<&2,C.Intent>,fees: C.Fees) -> Maybe<&2,I.Octets>:
  match i:
    case None{}: None{}
    case Some{p}: Some{C.packet(p,fees)}

def packed(+i: Maybe<&2,C.Intent>,+fees: C.Fees) ->
    {encoded(i,fees) == supplied(rebuilt(i),fees) : Maybe<&2,I.Octets>}:
  match i fees:
    case None{} _: {==}
    case Some{C.Intent{_,_,C.Native{_,_}}} C.Fees{_,_,_,_}: {==}
    case Some{C.Intent{_,_,C.Transfer{_,_,_}}} C.Fees{_,_,_,_}: {==}
    case Some{C.Intent{_,_,C.Approve{_,_,_}}} C.Fees{_,_,_,_}: {==}

law unsigned_bytes:
  for +c: C.Call
  for +fees: C.Fees
  {encoded(C.normalize(c),fees) == supplied(requested(c),fees) : Maybe<&2,I.Octets>}

def unsigned_bytes(c,fees):
  %same_call(c) : {encoded(C.normalize(c),fees) == supplied(_,fees) : Maybe<&2,I.Octets>}
  packed(C.normalize(c),fees)
