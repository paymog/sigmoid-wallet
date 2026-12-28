import Base
import ./base-fees.bend as F
import ./evm-budget.bend as B
import ./evm-batch.bend as M
import ../amount-word.bend as A
import ../decoding.bend as D
import bend-kit-int@0.2.0.0/int.bend as Int

def Fields() -> Data: List<&2,String>
def Field() -> Data: Maybe<&2,D.Octets>

def matches(xs: Fields, ys: Fields) -> Bool:
  match xs ys:
    case Nil{} Nil{}: True{}
    case a <> x b <> y: String.eq(a,b) && matches(x,y)
    case _ _: False{}

def total(+n: Nat, gas: Maybe<&2,Nat>, price: Field, data: Field, operator: Field) -> Field:
  do Maybe<&2,D.Octets>:
    g : Nat <- gas
    p : D.Octets <- price
    d : D.Octets <- data
    o : D.Octets <- operator
    return F.total(n,F.quote(n,g,p,d,o))

def quantity(+s: String, limit: Nat) -> Field:
  +hex = String.drop(s,2n)
  +n = String.length(hex)
  ok = String.starts_with(s,"0x") && Nat.is_lt(0n,n) && Nat.is_le(n,limit) && (Nat.is_eq(n,1n) || Bool.not(String.starts_with(hex,"0")))
  Bool.pick(Unit -> Field,ok,_ => D.hex(Bool.pick(String,Nat.is_eq(Nat.mod(n,2n),1n),"0","") ++ hex),_ => None{})(Unit{})

def little(s: String, limit: Nat) -> Field:
  do Maybe<&2,D.Octets>:
    bytes : D.Octets <- quantity(s,limit)
    return List.reverse(&2,Nat,bytes)

def gas_used(s: String, limit: Nat) -> Maybe<&2,Nat>:
  do Maybe<&2,Nat>:
    bytes : D.Octets <- quantity(s,8n)
    +gas : Nat = B.big(bytes,0n)
    B.bounded(Nat.is_lt(0n,gas) && Nat.is_le(gas,limit),gas)

# Long division keeps each gas × byte product and shifted remainder below the native Nat limit.
type Division is Data:
  Division{columns: D.Octets, remainder: Nat}

def step(+d: Nat, digit: Nat, high: Division) -> Division:
  Division{q,r} = high
  +x = Nat.add(digit,Nat.mul(256n,r))
  Division{Nat.div(x,d) <> q,Nat.mod(x,d)}

def divide(n: Nat, +d: Nat, +xs: D.Octets) -> Division:
  match n:
    case 0n: Division{[],0n}
    case 1n+k: step(d,B.digit(xs),divide(k,d,B.rest(xs)))

def quotient(value: Division) -> D.Octets:
  Division{q,_} = value
  q

def scale(+n: Nat, jovian: Bool, product: D.Octets) -> D.Octets:
  match jovian:
    case True{}: F.product(n,100n,product)
    case False{}: quotient(divide(n,1000000n,product))

def scaled(+n: Nat, jovian: Bool, gas: Nat, scalar: D.Octets, constant: D.Octets) -> D.Octets:
  M.plus(n,scale(n,jovian,F.product(n,gas,scalar)),constant)

type Fork is Data:
  Unknown{}
  Fjord{}
  Operator{jovian: Bool}

def fork(+mainnet: Bool, timestamp: Field) -> Fork:
  match timestamp:
    case None{}: Unknown{}
    case Some{bytes}:
      +time = A.le64(bytes)
      isthmus = Bool.pick(Nat,mainnet,1746806401n,1744905600n)
      jovian = Bool.pick(Nat,mainnet,1764691201n,1763568001n)
      fixed = Bool.not(Int.U64.is_lt(time,Int.U64{Int.Int.bits(64n,jovian)}))
      Bool.pick(Fork,Int.U64.is_lt(time,Int.U64{Int.Int.bits(64n,isthmus)}),Fjord{},Operator{fixed})

def operator(n: Nat, phase: Fork, gas: Maybe<&2,Nat>, scalar: Field, constant: Field) -> Field:
  match phase:
    case Unknown{}: None{}
    case Fjord{}: Some{[]}
    case Operator{fixed}:
      do Maybe<&2,D.Octets>:
        g : Nat <- gas
        s : D.Octets <- scalar
        c : D.Octets <- constant
        return scaled(n,fixed,g,s,c)

def fee(mainnet: Bool, timestamp: String, +gas: Maybe<&2,Nat>, price: String, data: String, scalar: String, constant: String) -> Field:
  phase = fork(mainnet,little(timestamp,16n))
  extra = operator(32n,phase,gas,little(scalar,8n),little(constant,16n))
  total(32n,gas,little(price,64n),little(data,64n),extra)

def display(value: Field) -> String:
  match value:
    case None{}: "Fee unknown."
    case Some{xs}: "Total fee: " ++ F.decimal(xs) ++ " wei."
