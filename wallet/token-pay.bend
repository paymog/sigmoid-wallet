import Base
import ./base-oracle.bend as Oracle
import ./base-fees.bend as Fees
import ./erc20.bend as Asset
import ./abi.bend as ABI
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./evm-pay.bend as Pay
import ./evm-budget.bend as Budget
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./core.bend as Core
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./store.bend as Store
import ./profile.bend as Profile
import ../evm/token.bend as T
import ../evm/grant.bend as Grant
import ./change.bend as Change
import ./approval.bend as A
import ../spend/rules.bend as Rules
import ../amount-word.bend as WordBytes
import ./result.bend as R
import ../evm/intent.bend as I
import ../input.bend as Input
import ../amount.bend as Amount
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json

def transfer(node: Core.Node, state: Domain.Tag, +sender: String, scale: String, contract: I.Octets, to: I.Octets, +units: I.Octets, tip: I.Octets, cap: I.Octets) -> IO(Pay.Call):
  +address = "0x" ++ D.hex_encode(contract)
  do IO<Pay.Call>:
    available : I.Octets <- Asset.balance(node, state, address, scale, sender)
    Input.check(Budget.covers(0n, [], units, available), "Insufficient token balance")
    return Pay.Call{sender, address, "data", "0x" ++ D.hex_encode(T.calldata(to, units)), Pay.quantity(tip), Pay.quantity(cap)}

def returned_true(result: Json.Val) -> Bool:
  match result:
    case Json.Str{b}: Maybe.default(&2, Bool, ABI.boolean(ABI.reply(Bytes.to_string(b))), False{})
    case _: False{}

def simulate(db: U32, +node: Core.Node, +net: I.Network, +block: String, call: Pay.Call, +gas: I.Octets) -> IO(Unit):
  do IO<Unit>:
    result : Json.Val <- Pay.simulate(node, Domain.state_tag(net, Some{block}), call, gas)
    Input.check(returned_true(result), "ERC-20 simulation did not return true at gas limit " ++ Amount.decimal(gas))
    E.check_tip(Domain.hyper(net), db, node, block, "Stale token simulation. Sync again")

def schema(db: U32) -> IO(Unit):
  Store.execute(db, "CREATE TABLE IF NOT EXISTS token_plans(plan TEXT PRIMARY KEY,scale TEXT)", [])

def observation(hyper: Bool, db: U32, node: Core.Node, id: String) -> IO(String):
  match hyper:
    case True{}: Store.scalar(db, "SELECT block FROM evm_plans WHERE id=?", [id])
    case False{}: E.block(node, "latest")

def simulate_transfer(db: U32, +node: Core.Node, +net: I.Network, +block: String, sender: String, scale: String, p: T.Payment) -> IO(Unit):
  T.Payment{_, _, tip, cap, gas, contract, to, units} = p
  do IO<Unit>:
    call : Pay.Call <- transfer(node, Domain.state_tag(net, Some{block}), sender, scale, contract, to, units, tip, cap)
    simulate(db, node, net, block, call, gas)

type Request is Data:
  Request{call: Pay.Call, prior: String}

def call(r: Request) -> Pay.Call:
  Request{c,_} = r
  c

def prior(r: Request) -> String:
  Request{_,v} = r
  v

def approval(+node: Core.Node, +state: Domain.Tag, +sender: String, +address: String, +spender: I.Octets, +units: I.Octets, tip: I.Octets, price: I.Octets, expected: Maybe<&2,String>) -> IO(Request):
  +target = Amount.decimal(units)
  +who = "0x" ++ D.hex_encode(spender)
  do IO<Request>:
    Input.check(Bool.not(I.equal_bytes(spender,List.replicate(Nat,20n,0n))), "The spender cannot be the zero address")
    Input.check(Bool.not(Change.unlimited(units)), "Unlimited approvals are not allowed")
    +current : I.Octets <- Asset.read_allowance(node,state,address,sender,who)
    +prior : String = Amount.decimal(current)
    Input.check(String.eq(prior,Maybe.default(&2,String,expected,prior)), "The allowance changed since preparation. Do not submit this approval")
    Input.check(Change.change(current,units), Bool.pick(String,String.eq(prior,target),"This allowance is already set","Revoke the current allowance first"))
    data : String = "0x" ++ D.hex_encode(Grant.calldata(spender,units))
    return Request{Pay.Call{sender,address,"data",data,Pay.quantity(tip),Pay.quantity(price)},prior}

def identity(db: U32, id: String, p: T.Payment) -> IO(String):
  T.Payment{_,nonce,_,_,_,contract,spender,units} = p
  Store.scalar(db,"SELECT a.asset FROM approval_plans a JOIN evm_plans e ON e.id=a.plan JOIN profiles p USING(name) " ++
      "JOIN erc20 t ON t.name=e.name AND t.id=a.asset AND t.genesis=e.genesis AND t.domain=p.chain||':'||p.network " ++
      "WHERE a.plan=? AND e.nonce=? AND t.contract=? AND a.spender=? AND a.target=?",
      [id,Amount.decimal(nonce),"0x" ++ D.hex_encode(contract),"0x" ++ D.hex_encode(spender),Amount.decimal(units)])

def loaded(+db: U32, +id: String, +text: String, net: I.Network) -> IO(T.Payment):
  do IO<T.Payment>:
    Input.check(String.starts_with(text,"approve:0x"), "Invalid saved allowance change")
    bytes : I.Octets <- Input.require(I.Octets,D.hex(String.drop(text,10n)),"Invalid saved approval")
    +p : T.Payment <- Input.accepted(T.Payment,Grant.prepare(bytes,net))
    _ : String <- identity(db,id,p)
    return p

def repeat_approval(+db: U32, id: String, +node: Core.Node, +net: I.Network, +block: String, sender: String, p: T.Payment) -> IO(String):
  T.Payment{_,_,tip,cap,gas,contract,spender,units} = p
  do IO<String>:
    +prior : String <- Store.scalar(db,"SELECT prior FROM approval_plans WHERE plan=?",[id])
    req : Request <- approval(node,Domain.state_tag(net,Some{block}),sender,"0x" ++ D.hex_encode(contract),spender,units,tip,cap,Some{prior})
    simulate(db,node,net,block,call(req),gas)
    return prior

def repeat(grant: Bool, +db: U32, +id: String, +node: Core.Node, +net: I.Network, sender: String, text: String) -> IO(Unit):
  match grant:
    case True{}:
      do IO<Unit>:
        p : T.Payment <- loaded(db,id,text,net)
        block : String <- E.block(node,"latest")
        _ : String <- repeat_approval(db,id,node,net,block,sender,p)
        return Unit{}
    case False{}:
      do IO<Unit>:
        scale : String <- Store.scalar(db, "SELECT scale FROM token_plans WHERE plan=?", [id])
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 8n)), "Invalid saved transfer")
        p : T.Payment <- Input.accepted(T.Payment, T.prepare(bytes, net))
        block : String <- observation(Domain.hyper(net), db, node, id)
        simulate_transfer(db, node, net, block, sender, scale, p)

def recheck(token: Bool, +text: String, +db: U32, +id: String, node: Core.Node) -> IO(Unit):
  match token:
    case False{}: IO.pure(Unit,Unit{})
    case True{}:
      do IO<Unit>:
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans JOIN profiles USING(name) WHERE id=?", [id])
        net : I.Network <- E.network(domain)
        sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
        repeat(String.starts_with(text,"approve:"),db,id,node,net,sender,text)

def moved(-T: Data, mode: A.Mode, +db: U32, id: String) -> IO(T):
  do IO<T>:
    Store.execute(db,"UPDATE evm_plans SET state='prepared' WHERE id=?",[id])
    Store.finish(db)
    A.fail(T,mode,"The receipt or allowance read is not canonical. The allowance is unknown")

def save_result(+db: U32, +id: String, domain: String, owner: String, address: String, who: String, +tip: String, +target: String, +verdict: String, +actual: String) -> IO(String):
  do IO<String>:
    name : String <- Store.scalar(db,"SELECT name FROM evm_plans WHERE id=?",[id])
    root : String <- Store.scalar(db,"SELECT genesis FROM evm_plans WHERE id=?",[id])
    asset : String <- Store.scalar(db,"SELECT asset FROM approval_plans WHERE plan=?",[id])
    Asset.save_allowance(db,name,asset,domain,root,address,owner,who,actual,tip)
    Store.execute(db,"UPDATE approval_plans SET verdict=?,observed=?,block=? WHERE plan=?",[verdict,actual,tip,id])
    return "; allowance " ++ verdict ++ ": requested " ++ target ++ ", observed " ++ actual ++ " at " ++ tip

def observation_result(value: Change.Verdict, mode: A.Mode, db: U32, id: String, domain: String, owner: String, address: String, who: String, tip: String, +target: String) -> IO(String):
  match value:
    case Change.Moved{}: moved(String,mode,db,id)
    case Change.Unknown{}:
      do IO<String>:
        Store.execute(db,"UPDATE approval_plans SET verdict='unknown',observed=NULL,block=NULL WHERE plan=?",[id])
        return "; could not verify the allowance"
    case Change.Set{}: save_result(db,id,domain,owner,address,who,tip,target,"set",target)
    case Change.Different{actual}: save_result(db,id,domain,owner,address,who,tip,target,"different",actual)
    case Change.Failed{actual}: save_result(db,id,domain,owner,address,who,tip,target,"failed",actual)

def observed(mode: A.Mode, +db: U32, +node: Core.Node, +id: String, domain: String, success: Bool, +height: String, block: String, p: T.Payment) -> IO(String):
  T.Payment{net,_,_,_,_,contract,spender,+units} = p
  target = Amount.decimal(units)
  +address = "0x" ++ D.hex_encode(contract)
  +who = "0x" ++ D.hex_encode(spender)
  do IO<String>:
    +owner : String <- Store.scalar(db,"SELECT sender FROM evm_plans WHERE id=?",[id])
    number : Json.Val <- Rpc.get(node,"eth_blockNumber",[])
    +head : String <- E.text(Some{number})
    latest : I.Octets <- Pay.number(head)
    included : I.Octets <- Pay.number(height)
    +tip : String <- E.block(node,head)
    raw : String <- Asset.observe(node,Domain.state_tag(net,Some{tip}),address,owner,who)
    current : String <- E.block(node,head)
    receipt : String <- E.block(node,height)
    verdict : Change.Verdict = Change.verdict(success,block,receipt,tip,current,included,latest,raw,units)
    observation_result(verdict,mode,db,id,domain,owner,address,who,tip,target)

def settlement(grant: Bool, mode: A.Mode, +db: U32, node: Core.Node, +id: String, text: String, success: Bool, height: String, block: String) -> IO(String):
  match grant:
    case False{}: IO.pure(String,"")
    case True{}:
      do IO<String>:
        +domain : String <- Store.scalar(db,"SELECT chain||':'||network FROM evm_plans JOIN profiles USING(name) WHERE id=?",[id])
        net : I.Network <- E.network(domain)
        p : T.Payment <- loaded(db,id,text,net)
        observed(mode,db,node,id,domain,success,height,block,p)

def amount(grant: Bool, value: String) -> IO(I.Octets):
  match grant:
    case False{}: Pay.number(value)
    case True{}:
      do IO<I.Octets>:
        w : Word(256n) <- Input.require(Word(256n),Rules.limit(value),"Expected a uint256 in decimal base units")
        return WordBytes.octets(32n,w,[])

def request(token: Maybe<&2,String>, +db: U32, +node: Core.Node, +net: I.Network, +block: String, sender: String, scale: String, +contract: I.Octets, recipient: I.Octets, units: I.Octets, tip: I.Octets, price: I.Octets) -> IO(Request):
  match token:
    case None{}:
      do IO<Request>:
        call : Pay.Call <- transfer(node,Domain.state_tag(net,Some{block}),sender,scale,contract,recipient,units,tip,price)
        return Request{call,""}
    case Some{address}:
      do IO<Request>:
        +expected : String <- Asset.contract(address)
        Input.check(String.eq(expected,"0x" ++ D.hex_encode(contract)), "Token contract does not match the saved token")
        E.check_tip(Domain.hyper(net),db,node,block,"Stale EVM snapshot. Sync again")
        approval(node,Domain.state_tag(net,Some{block}),sender,expected,recipient,units,tip,price,None{})

def payload(grant: Bool, +db: U32, id: String, asset: String, scale: String, prior: String, net: I.Network, +p: T.Payment) -> IO(String):
  match grant:
    case False{}:
      do IO<String>:
        +bytes : I.Octets = T.raw(p)
        _ : T.Payment <- Input.accepted(T.Payment,T.prepare(bytes,net))
        schema(db)
        Store.execute(db, "INSERT INTO token_plans VALUES(?,?)", [id,scale])
        return "erc20:0x" ++ D.hex_encode(bytes)
    case True{}:
      T.Payment{_,_,_,_,_,_,spender,units} = p
      do IO<String>:
        bytes : I.Octets <- Input.accepted(I.Octets,Change.encode(p))
        Store.execute(db,"CREATE TABLE IF NOT EXISTS approval_plans(plan TEXT PRIMARY KEY,asset TEXT NOT NULL,spender TEXT NOT NULL,prior TEXT NOT NULL,target TEXT NOT NULL,observed TEXT,verdict TEXT,block TEXT)",[])
        Store.execute(db,"INSERT INTO approval_plans(plan,asset,spender,prior,target) VALUES(?,?,?,?,?)",[id,asset,"0x" ++ D.hex_encode(spender),prior,Amount.decimal(units)])
        return "approve:0x" ++ D.hex_encode(bytes)

def reply(grant: Bool, id: String, unsigned: String, +report: String) -> String:
  match grant:
    case False{}: Oracle.output(unsigned,report)
    case True{}:
      extra = Bool.pick(String,String.is_empty(report),"",",\"baseFeeEstimate\":" ++ report)
      R.encode(R.Success{"evm-approve","{\"plan\":" ++ R.quote(id) ++ ",\"payload\":" ++ R.quote(unsigned) ++ extra ++ "}"})

def stage(+token: Maybe<&2,String>, args: List<String>, +target: Store.Target) -> IO(Unit):
  match args:
    case [+name, port, +id, +asset, dest, value, priority, cap, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        to : String <- Asset.contract(dest)
        +recipient : I.Octets <- Input.require(I.Octets, D.hex(String.drop(to, 2n)), "Invalid recipient")
        +grant : Bool = Maybe.is_some(&2,String,token)
        +amount : I.Octets <- amount(grant,value)
        +tip : I.Octets <- Pay.number(priority)
        +price : I.Octets <- Pay.number(cap)
        +limit : I.Octets <- Pay.number(budget)
        +floor : Nat = 100000n
        Pay.require_budget(floor, price, amount, limit)
        +db : U32 <- Store.payment(target, name, "evm-sync")
        Store.token(db, name, asset, "erc20", "evm-token")
        +domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
        +net : I.Network <- E.network(domain)
        +sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
        +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
        +block : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
        +expected : String <- Store.scalar(db, "SELECT nonce FROM evm_accounts WHERE name=? AND (length(base),base)<=(length(?2),?2)", [name, Amount.decimal(price)])
        address : String <- Store.scalar(db, "SELECT contract FROM erc20 WHERE name=? AND id=? AND genesis=? AND block=? AND domain=?", [name,asset,root,block,domain])
        +scale : String <- Store.scalar(db, "SELECT scale FROM erc20 WHERE name=? AND id=?", [name,asset])
        +contract : I.Octets <- Input.require(I.Octets, D.hex(String.drop(address, 2n)), "Invalid token")
        +node : Core.Node <- E.connect(db, net, port, root)
        +state : Domain.Tag = Domain.state_tag(net, Some{block})
        balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.tag(state)])
        raw : String <- E.text(Some{balance})
        +funds : I.Octets <- Pay.number(raw)
        +units : I.Octets = Change.pad(amount)
        +req : Request <- request(token,db,node,net,block,sender,scale,contract,recipient,units,tip,price)
        +call : Pay.Call = call(req)
        +gas : Nat <- Pay.estimate(node, state, call, floor, price, amount, limit)
        Input.check(Budget.covers(gas, price, [], funds), "Insufficient native balance for gas")
        nonce : I.Octets <- Pay.pending(net, node, sender, expected)
        +encoded : I.Octets = Pay.gas_bytes(gas)
        p : T.Payment = T.Payment{net,nonce,tip,price,encoded,contract,recipient,units}
        simulate(db, node, net, block, call, encoded)
        +unsigned : String <- payload(grant,db,id,asset,scale,prior(req),net,p)
        size : Nat = Oracle.size(unsigned)
        oracle : Maybe<&2,Bool> <- Oracle.context(I.rollup(net),db,node,block)
        quote : Fees.Quote <- Oracle.estimate(oracle,db,node,block,id,unsigned,size,gas,price)
        report : String <- Oracle.check(I.rollup(net),db,node,block,quote,[],funds,limit)
        Pay.save(db, net, id, name, root, sender, expected, block, unsigned, limit)
        Store.publish(target, db, reply(grant,id,unsigned,report))
    case other:
      Pay.invalid(other, "Expected NAME PORT PLAN ASSET TO UNITS PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")

def run(+token: Maybe<&2,String>, args: List<String>, file: String) -> IO(Unit):
  stage(token, args, Store.Standalone{file})
