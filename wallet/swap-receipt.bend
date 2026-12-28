import Base
import ./abi.bend as ABI
import ./approval.bend as A
import ./base-receipt.bend as Fee
import ./base-settlement.bend as Receipt
import ./core.bend as Core
import ./erc20.bend as ERC
import ./evm.bend as E
import ./evm-budget.bend as Budget
import ./evm-domain.bend as Domain
import ./evm-outcome.bend as O
import ./evm-speed.bend as Speed
import ./evm-speed-up.bend as Replace
import ./rpc.bend as Rpc
import ./store.bend as Store
import ./swap-settlement.bend as S
import ./vault-plan.bend as Plan
import ./delta.bend as Delta
import ./swap.bend as Swap
import ../evm/vault.bend as V
import ./watch.bend as W
import ../amount.bend as Amount
import ../amount-word.bend as Bytes
import ../decoding.bend as D
import ../evm/intent.bend as I
import ../evm/swap.bend as X
import bend-kit-json@0.7.3.3/json.bend as Json

def balance(node: Core.Node, token: String, account: String, block: String) -> IO(Fee.Field):
  data = "0x70a08231" ++ String.repeat("0",24n) ++ String.drop(account,2n)
  do IO<Fee.Field>:
    reply : Core.Reply <- Core.request(node,"eth_call",ERC.params(Domain.Pinned{block},token,data),10)
    return ABI.decode(ERC.answer(reply))

def topic(address: String) -> String: "0x" ++ String.repeat("0",24n) ++ String.drop(address,2n)

# Expect one Transfer per token. Never sum duplicate events.
def leg(db: U32, +node: Core.Node, doc: String, +account: String, +pool: String, +token: String, +spent: Bool, parent: String, block: String) -> IO(S.Leg<256n>):
  from = Bool.pick(String,spent,account,pool)
  to = Bool.pick(String,spent,pool,account)
  do IO<S.Leg<256n>>:
    raw : String <- Store.scalar(db,"SELECT CASE WHEN count(*)=1 AND json_type(?1,'$.logs')='array' AND json_array_length(value,'$.topics')=3 AND ?3<>?4 " ++
      "AND lower(value->>'$.topics[1]')=?3 AND lower(value->>'$.topics[2]')=?4 AND value->>'transactionHash'=?1->>'transactionHash' AND value->>'blockHash'=?1->>'blockHash' AND value->>'blockNumber'=?1->>'blockNumber' " ++
      "AND json_type(value,'$.removed')='false' AND json_type(value,'$.data')='text' AND NOT EXISTS(SELECT 1 FROM json_tree(?1) GROUP BY parent,key HAVING count(*)>1) " ++
      "THEN value->>'data' ELSE '' END FROM json_each(?1,'$.logs') WHERE type='object' AND lower(value->>'address')=?2 AND lower(value->>'$.topics[0]')='0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef'", [doc,token,topic(from),topic(to)])
    before : Fee.Field <- balance(node,token,account,parent)
    after : Fee.Field <- balance(node,token,account,block)
    return S.evidence(ABI.decode(raw),spent,before,after)

def note(h: S.History) -> String:
  match h:
    case S.Match{}: " (block balances agree)"
    case S.Conflict{}: " (block balances disagree)"
    case S.Unavailable{}: " (block balances unavailable)"

def show(leg: S.Leg<256n>, +spent: Bool, +term: Word(256n)) -> String:
  match leg:
    case S.Missing{}: "unknown (missing, invalid or duplicate Transfer)"
    case S.Transfer{+value, h}:
      +cmp = Word.cmp(256n,value,term)
      difference = Bool.pick(String,spent,"not the exact input ","below the minimum ") ++ Amount.decimal(Bytes.octets(32n,term,[]))
      +ok = Bool.pick(Bool,spent,Cmp.is_eq(cmp),Cmp.is_ge(cmp))
      Amount.decimal(Bytes.octets(32n,value,[])) ++ Bool.pick(String,ok,"",", " ++ difference) ++ note(h)

def label(v: S.Verdict) -> String:
  match v:
    case S.Complete{}: "complete"
    case S.Unknown{}: "unknown"
    case S.Different{}: "differs from signed terms"

type Flow is Data:
  Flow{sender: String, cap: I.Octets, gas: I.Octets, kind: String, input: String, output: String, to: String, from: String, exact: I.Octets, floor: I.Octets, preview: Fee.Field}

def flow(p: Speed.Payment, mode: A.Mode, db: U32, plan: String) -> IO(Flow):
  match p:
    case Speed.Swap{+sender,_,X.Terms{_,_,cap,g,a,b,_,_,x,y}}:
      +input = Plan.address(a)
      +output = Plan.address(b)
      do IO<Flow>:
        +pool : String <- Store.scalar(db,"SELECT q.pool FROM evm_plans e JOIN swap_plans s ON e.original=s.plan JOIN swap_quotes q ON q.name=s.name AND q.id=s.quote WHERE e.id=? AND q.account=e.sender AND q.genesis=e.genesis AND q.token_in=? AND q.token_out=?",[plan,input,output])
        return Flow{sender,cap,g,"swap",input,output,pool,pool,x,y,None{}}
    case Speed.Vault{sender,Plan.Pins{_,v,a,preview},V.Terms{_,_,cap,g,+r,x}}:
      +vault = Plan.address(v)
      +asset = Plan.address(a)
      +zero = Swap.zero()
      IO.pure(Flow,Flow{sender,cap,g,Plan.action(r),Bool.pick(String,r,vault,asset),Bool.pick(String,r,asset,vault),Bool.pick(String,r,zero,vault),Bool.pick(String,r,vault,zero),x,List.replicate(Nat,32n,0n),Some{preview}})
    case _: A.fail(Flow,mode,"Expected a saved swap or vault request")

def difference(d: Delta.Change<256n>) -> String:
  match d:
    case Delta.Loss{n}: Delta.show(Delta.Loss{n}) ++ " (lower than the estimate)"
    case Delta.Gain{+n}: Bool.pick(String,Cmp.is_eq(Word.cmp(256n,n,Word.zero(256n))),"0","+" ++ Delta.show(Delta.Gain{n}) ++ " (higher than the estimate)")

def estimate(preview: Fee.Field, credit: S.Leg<256n>) -> String:
  match preview credit:
    case None{} _: ""
    case Some{+xs} S.Transfer{amount,_}: "; preparation estimate " ++ Amount.decimal(xs) ++ "; logged output minus estimate " ++ difference(S.difference(xs,amount))
    case Some{xs} S.Missing{}: "; preparation estimate " ++ Amount.decimal(xs) ++ "; difference unknown"

def report(success: Bool, +db: U32, +node: Core.Node, height: String, +block: String, +doc: String, flow: Flow) -> IO(String):
  match success flow:
    case False{} Flow{_,_,_,kind,_,_,_,_,_,_,_}: IO.pure(String,"; " ++ kind ++ " reverted")
    case True{} Flow{+sender,_,_,+kind,+input,+output,to,from,x,y,+preview}:
      +exact = S.word(x)
      +minimum = S.word(y)
      +inputLabel = Bool.pick(String,String.eq(kind,"deposit"),"assets spent ","shares spent ")
      +outputLabel = Bool.pick(String,String.eq(kind,"deposit"),"shares received ","assets received ")
      +vault = Maybe.is_some(&2,I.Octets,preview)
      do IO<String>:
        header : Json.Val <- Rpc.get(node,"eth_getBlockByNumber",[W.string(height),Json.Flag{False{}}])
        raw : String <- Store.scalar(db,"SELECT ?1->>'parentHash' WHERE ?1->>'hash'=?2",[Rpc.json(header),block])
        +parent : String <- E.hash(raw)
        +debit : S.Leg<256n> <- leg(db,node,doc,sender,to,input,True{},parent,block)
        +credit : S.Leg<256n> <- leg(db,node,doc,sender,from,output,False{},parent,block)
        result : String = label(S.classify(256n,exact,minimum,debit,credit))
        return "; " ++ kind ++ " " ++ result ++ "; Transfer logs (base units): " ++ Bool.pick(String,vault,inputLabel,"input spent ") ++ show(debit,True{},exact) ++ " of " ++ input ++ "; " ++ Bool.pick(String,vault,outputLabel,"output received ") ++ show(credit,False{},minimum) ++ " of " ++ output ++ estimate(preview,credit)

def paid(gas: Maybe<&2,Nat>, price: Fee.Field, cap: I.Octets) -> String:
  match gas price:
    case Some{n} Some{+p}: Bool.pick(String,I.ordered(p,cap),Budget.max_fee(n,p) ++ " wei","unknown")
    case _ _: "unknown"

def save(+f: Flow, mode: A.Mode, +db: U32, +node: Core.Node, +plan: String, hash: String, success: Bool, base: Bool, +height: String, +block: String, +doc: String, state: String) -> IO(String):
  Flow{_,cap,g,_,_,_,_,_,_,_,_} = f
  do IO<String>:
    gas : String <- Receipt.field(db,doc,"gasUsed")
    price : String <- Receipt.field(db,doc,"effectiveGasPrice")
    fee : String = paid(Fee.gas_used(gas,Budget.big(g,0n)),Fee.quantity(price,64n),cap)
    result : String <- report(success,db,node,height,block,doc,f)
    current : String <- E.block(node,height)
    A.check(mode,String.eq(current,block),"Settlement unknown. The block changed")
    +detail : String = result ++ Bool.pick(String,base,"","; gas paid " ++ fee ++ ". Not final. The block can change.")
    Store.execute(db,"CREATE TABLE IF NOT EXISTS swap_receipts(plan TEXT PRIMARY KEY,txid TEXT,state TEXT,detail TEXT)",[])
    Store.execute(db,"INSERT OR REPLACE INTO swap_receipts VALUES(?,?,?,?)",[plan,hash,state,detail])
    return detail

def settle(swap: Bool, +mode: A.Mode, +db: U32, +node: Core.Node, +net: I.Network, text: String, state: String, receipt: O.Receipt) -> IO(String):
  match swap:
    case False{}: IO.pure(String,"")
    case True{}:
      O.Receipt{+plan,+hash,success,+height,+block,+doc} = receipt
      do IO<String>:
        +sender : String <- Store.scalar(db,"SELECT sender FROM evm_plans WHERE id=?",[plan])
        +p : Speed.Payment <- Replace.decode(db,plan,net,sender,text)
        +base : Bool = I.rollup(net)
        _ : String <- Bool.pick(Unit -> IO(String),base,_ => IO.pure(String,""),_ => Receipt.verify(mode,db,node,net,p,hash,block,height,doc))(Unit{})
        f : Flow <- flow(p,mode,db,plan)
        save(f,mode,db,node,plan,hash,success,base,height,block,doc,state)
