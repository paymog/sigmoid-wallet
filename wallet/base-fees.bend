import Base
import ./evm-batch.bend as M
import ./evm-budget.bend as B
import ../evm/intent.bend as I
import ../amount.bend as Amount

# Little-endian columns, not truncated bytes. At most 128 * 2^24 gas per batch.
type Quote is Data:
  Quote{execution: I.Octets, data: I.Octets, operator: I.Octets}

def add(+n: Nat, a: Quote, b: Quote) -> Quote:
  Quote{e,d,o} = a
  Quote{x,y,z} = b
  Quote{M.plus(n,e,x),M.plus(n,d,y),M.plus(n,o,z)}

def product(n: Nat, +g: Nat, +p: I.Octets) -> I.Octets:
  match n:
    case 0n: []
    case 1n+k: Nat.mul(g,B.digit(p)) <> product(k,g,B.rest(p))

def quote(n: Nat, g: Nat, p: I.Octets, d: I.Octets, o: I.Octets) -> Quote:
  Quote{product(n,g,p),d,o}

def execution(q: Quote) -> I.Octets:
  Quote{e,_,_} = q
  e

def margin(n: Nat, q: Quote) -> I.Octets:
  Quote{_,d,o} = q
  M.plus(n,d,o)

def total(+n: Nat, +q: Quote) -> I.Octets:
  M.plus(n,execution(q),margin(n,q))

def funded(+n: Nat, +q: Quote, v: I.Octets, b: I.Octets) -> Bool:
  due = M.plus(n,total(n,q),M.plus(n,margin(n,q),v))
  B.fits(n,0n,[],due,b,0n)

def permitted(+n: Nat, +q: Quote, v: I.Octets, b: I.Octets, c: I.Octets) -> Bool:
  funded(n,q,v,b) && B.fits(n,0n,[],execution(q),c,0n)

def finish(n: Nat, +carry: Nat, acc: I.Octets) -> I.Octets:
  match n:
    case 0n: acc
    case 1n+k: finish(k,Nat.div(carry,256n),Nat.mod(carry,256n) <> acc)

def normalize(xs: I.Octets, carry: Nat, acc: I.Octets) -> I.Octets:
  match xs:
    case Nil{}: finish(4n,carry,acc)
    case x <> rest:
      +a = Nat.add(x,carry)
      normalize(rest,Nat.div(a,256n),Nat.mod(a,256n) <> acc)

def decimal(xs: I.Octets) -> String:
  Amount.decimal(normalize(xs,0n,[]))

def report(+q: Quote, block: String) -> String:
  Quote{e,d,o} = q
  "{\"block\":\"" ++ block ++ "\",\"executionMaxWei\":\"" ++ decimal(e) ++
  "\",\"dataEstimateWei\":\"" ++ decimal(d) ++ "\",\"operatorEstimateWei\":\"" ++ decimal(o) ++
  "\",\"totalEstimateWei\":\"" ++ decimal(total(32n,q)) ++ "\",\"balanceMarginWei\":\"" ++ decimal(margin(32n,q)) ++ "\"}"
