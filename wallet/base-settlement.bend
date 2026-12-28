import Base
import ./base-receipt.bend as R
import ./base-oracle.bend as Oracle
import ./base-fees.bend as Fees
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./evm-pay.bend as Pay
import ./evm-speed.bend as S
import ./evm-speed-up.bend as Speed
import ./evm-outcome.bend as O
import ./approval.bend as A
import ./core.bend as Core
import ./rpc.bend as Rpc
import ./store.bend as Store
import ./watch.bend as W
import ../evm/intent.bend as I
import ../evm/token.bend as T
import ../evm/swap.bend as X
import ../evm/vault.bend as V
import ./vault-plan.bend as Plan
import ../evm/uniswap.bend as U
import ../evm/grant.bend as Grant
import ../decoding.bend as D
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json

def maximum(fees: S.Fees) -> I.Octets:
  S.Fees{_,price} = fees
  price

def recheck(base: Bool, id: String, +block: String, +net: I.Network, +db: U32, +node: Core.Node, +sender: String, nonce: String, +text: String) -> IO(Unit):
  match base:
    case False{}: IO.pure(Unit,Unit{})
    case True{}:
      do IO<Unit>:
        +p : S.Payment <- Speed.decode(db,id,net,sender,text)
        units : Nat <- Speed.gas(p,nonce)
        reply : Json.Val <- Rpc.get(node,"eth_getBalance",[W.string(sender),E.tag(Domain.Pinned{block})])
        amount : String <- E.text(Some{reply})
        funds : I.Octets <- Pay.number(amount)
        operator : Bool <- Oracle.fork(node,block)
        price : I.Octets = maximum(S.fees(p))
        q : Fees.Quote <- Oracle.current(operator,node,block,Oracle.size(text),units,price)
        Input.check(Fees.funded(32n,q,Oracle.le(Speed.value(p)),Oracle.le(funds)),"Insufficient balance for value, execution and twice the current Base data and operator fees")
        E.check_tip(False{},db,node,block,"Base fee estimate changed. Check the payment again")

def expected(p: S.Payment) -> R.Fields:
  match p:
    case S.Vault{sender,Plan.Pins{owner,v,_,_},V.Terms{n,_,_,_,r,x}}:
      [sender,Pay.quantity(n),Plan.address(v),"0x0",Plan.address(Plan.calldata(r,owner,x))]
    case S.Swap{sender,owner,X.Terms{n,_,_,_,a,b,f,d,x,y}}:
      [sender,Pay.quantity(n),U.router(),"0x0","0x" ++ D.hex_encode(X.call(owner,a,b,f,d,x,y))]
    case S.Native{sender,I.Transfer{_,nonce,_,_,_,to,value}}:
      [sender,Pay.quantity(nonce),"0x" ++ D.hex_encode(to),Pay.quantity(value),"0x"]
    case S.Token{sender,T.Payment{_,nonce,_,_,_,contract,+to,+units},grant}:
      data = Bool.pick(Unit -> I.Octets,grant,_ => Grant.calldata(to,units),_ => T.calldata(to,units))(Unit{})
      [sender,Pay.quantity(nonce),"0x" ++ D.hex_encode(contract),"0x0","0x" ++ D.hex_encode(data)]

def field(db: U32, doc: String, key: String) -> IO(String):
  Store.scalar(db,"SELECT CASE WHEN count(*)=1 AND type='text' THEN value ELSE '' END FROM json_each(?) WHERE key=?",[doc,key])

def verify(+mode: A.Mode, +db: U32, +node: Core.Node, +net: I.Network, +p: S.Payment, +hash: String, +block: String, +height: String, doc: String) -> IO(String):
  do IO<String>:
    transaction : Json.Val <- Rpc.get(node,"eth_getTransactionByHash",[W.string(hash)])
    +tx : String = Rpc.json(transaction)
    id : String <- field(db,tx,"hash")
    chain : String <- field(db,tx,"chainId")
    mined : String <- field(db,tx,"blockHash")
    number : String <- field(db,tx,"blockNumber")
    from : String <- field(db,tx,"from")
    nonce : String <- field(db,tx,"nonce")
    +to : String <- field(db,tx,"to")
    value : String <- field(db,tx,"value")
    data : String <- field(db,tx,"input")
    destination : String <- field(db,doc,"to")
    A.check(mode,R.matches([hash,Domain.quantity(I.chain(net)),block,height,D.hex_text(to)],[id,chain,mined,number,D.hex_text(destination)]) && R.matches(expected(p),[D.hex_text(from),nonce,D.hex_text(to),value,D.hex_text(data)]),"EVM transaction does not match the payment or receipt")
    header : Json.Val <- Rpc.get(node,"eth_getBlockByNumber",[W.string(height),Json.Flag{False{}}])
    +canonical : String = Rpc.json(header)
    member : String <- Store.scalar(db,"SELECT CAST(count(*) AS TEXT) FROM json_each(?1,'$.transactions') WHERE ?1->>'hash'=?2 AND ?1->>'number'=?3 AND value=?4",[canonical,block,height,hash])
    A.check(mode,String.eq(member,"1"),"EVM transaction is not in the canonical block")
    field(db,canonical,"timestamp")

def settle(base: Bool, mode: A.Mode, +db: U32, node: Core.Node, +net: I.Network, text: String, state: String, receipt: O.Receipt) -> IO(String):
  match base:
    case False{}: IO.pure(String,"")
    case True{}:
      O.Receipt{+plan,+hash,_,height,block,+doc} = receipt
      do IO<String>:
        sender : String <- Store.scalar(db,"SELECT sender FROM evm_plans WHERE id=?",[plan])
        nonce : String <- Store.scalar(db,"SELECT nonce FROM evm_plans WHERE id=?",[plan])
        +p : S.Payment <- Speed.decode(db,plan,net,sender,text)
        limit : Nat <- Speed.gas(p,nonce)
        time : String <- verify(mode,db,node,net,p,hash,block,height,doc)
        gas : String <- field(db,doc,"gasUsed")
        price : String <- field(db,doc,"effectiveGasPrice")
        data : String <- field(db,doc,"l1Fee")
        scalar : String <- field(db,doc,"operatorFeeScalar")
        constant : String <- field(db,doc,"operatorFeeConstant")
        fee : R.Field = R.fee(String.eq(I.profile(net),"base:mainnet"),time,R.gas_used(gas,limit),price,data,scalar,constant)
        +detail : String = " " ++ R.display(fee) ++ " Not final. The block can change."
        Store.execute(db,"CREATE TABLE IF NOT EXISTS base_receipts(plan TEXT PRIMARY KEY,txid TEXT NOT NULL,state TEXT NOT NULL,detail TEXT NOT NULL)",[])
        Store.execute(db,"INSERT OR REPLACE INTO base_receipts VALUES(?,?,?,?)",[plan,hash,state,detail])
        return detail
