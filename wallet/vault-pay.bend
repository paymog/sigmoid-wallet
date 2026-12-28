import Base
import ./base-fees.bend as Fees
import ./base-oracle.bend as Oracle
import ./core.bend as Core
import ./erc20.bend as ERC
import ./evm.bend as E
import ./evm-budget.bend as Budget
import ./evm-domain.bend as Domain
import ./evm-pay.bend as Pay
import ./profile.bend as Profile
import ./rpc.bend as Rpc
import ./store.bend as Store
import ./swap-pay.bend as Swap
import ./vault.bend as Vault
import ./vault-plan.bend as Plan
import ./watch.bend as W
import ../amount.bend as Amount
import ../amount-word.bend as Bytes
import ../decoding.bend as D
import ../evm/intent.bend as I
import ../evm/vault.bend as V
import ../input.bend as Input
import ../spend/rules.bend as Rules
import bend-kit-json@0.7.3.3/json.bend as Json

def usage() -> String: "evm-vault-prepare NAME PORT PLAN VAULT ASSET deposit|redeem AMOUNT PRIORITY MAX_FEE_PER_GAS GAS_BUDGET"

def allowance(redeem: Bool, node: Core.Node, state: Domain.Tag, +asset: String, sender: String, +vault: String, +x: I.Octets) -> IO(Unit):
  match redeem:
    case True{}: IO.pure(Unit,Unit{})
    case False{}:
      do IO<Unit>:
        allowed : I.Octets <- ERC.read_allowance(node,state,asset,sender,vault)
        Input.check(I.equal_bytes(x,allowed),"Use evm-approve to approve exactly " ++ Amount.decimal(x) ++ " base units of " ++ asset ++ " for " ++ vault)

def compare(saved: I.Octets, +fresh: I.Octets, unit: String) -> IO(Unit):
  match saved:
    case Nil{}: IO.print_err("Preview: " ++ Amount.decimal(fresh) ++ unit)
    case +prior:
      do IO<Unit>:
        IO.print_err("Saved preview: " ++ Amount.decimal(prior) ++ "; fresh preview: " ++ Amount.decimal(fresh) ++ unit)
        Input.check(I.ordered(prior,fresh),"The preview fell. Prepare again.")

type Checked is Data:
  Checked{unsigned: String, preview: I.Octets, funds: I.Octets, gas: Nat}

def anchor(hyper: Bool, +db: U32, node: Core.Node, plan: String) -> IO(Unit):
  match hyper:
    case False{}: IO.pure(Unit,Unit{})
    case True{}:
      do IO<Unit>:
        name : String <- Store.scalar(db,"SELECT name FROM evm_plans WHERE id=?",[plan])
        Vault.lower_bound(True{},db,node,name)

def unsigned(result: Checked) -> String:
  Checked{text,_,_,_} = result
  text

def simulate(+db: U32, +node: Core.Node, +net: I.Network, +block: String, +sender: String, pins: Plan.Pins, terms: V.Terms, budget: Maybe<&2,I.Octets>) -> IO(Checked):
  Plan.Pins{+owner,+v,+a,saved} = pins
  V.Terms{n,+t,+c,g,+r,+x} = terms
  +vault = Plan.address(v)
  +asset = Plan.address(a)
  +state : Domain.Tag = Domain.Pinned{block}
  do IO<Checked>:
    header : Json.Val <- Rpc.get(node,"eth_getBlockByHash",[W.string(block),Json.Flag{False{}}])
    +doc : String = Rpc.json(header)
    stamp : String <- Store.scalar(db,"SELECT ?1->>'timestamp' WHERE ?1->>'hash'=?2",[doc,block])
    at : String <- E.decimal(stamp)
    Swap.price(db,doc,t,c)
    Vault.verify(node,state,vault,asset)
    available : I.Octets <- ERC.balance(node,state,Bool.pick(String,r,vault,asset),"-",sender)
    Input.check(I.ordered(x,available),Bool.pick(String,r,"Insufficient shares","Insufficient asset balance"))
    allowance(r,node,state,asset,sender,vault,x)
    limit : Vault.Field <- Vault.read(node,state,vault,Bool.pick(String,r,"0xd905777e","0x402d267d") ++ String.repeat("0",24n) ++ D.hex_encode(owner))
    +method : String = Bool.pick(String,r,"maxRedeem","maxDeposit")
    cap : I.Octets <- Input.require(I.Octets,limit,"Unsupported " ++ method)
    Input.check(I.ordered(x,cap),"Amount exceeds " ++ method)
    quote : Vault.Field <- Vault.read(node,state,vault,Bool.pick(String,r,"0x4cdad506","0xef8b30f7") ++ D.hex_encode(x))
    +preview : I.Octets <- Input.require(I.Octets,quote,"Unsupported vault preview")
    call : Pay.Call = Pay.Call{sender,vault,"data",Plan.address(Plan.calldata(r,owner,x)),Pay.quantity(t),Pay.quantity(c)}
    +execution : Swap.Execution <- Swap.execute(budget,node,state,call,c,x,g,"vault")
    +gas : I.Octets = Swap.limit(execution)
    +raw : I.Octets = V.raw(net,owner,v,V.Terms{n,t,c,gas,r,x})
    _ : V.Request <- Input.require(V.Request,V.decide(raw,net,owner,v,a),"Invalid vault terms or fees")
    E.check_tip(False{},db,node,block,"Stale vault simulation. Sync again")
    recent : String <- Store.scalar(db,"SELECT CASE WHEN CAST(? AS INTEGER) BETWEEN unixepoch()-300 AND unixepoch()+15 THEN 'yes' ELSE 'no' END",[at])
    Input.check(String.eq(recent,"yes"),"Stale block. Check your node and clock")
    IO.print_err("Offline flags: --vault " ++ vault ++ " --asset " ++ asset ++ "\nThis local check does not bind the vault after sending. Its rate, fees or code can change.")
    compare(saved,preview,Bool.pick(String,r," asset base units"," share base units"))
    return Checked{"vault:0x" ++ D.hex_encode(raw),preview,Swap.funds(execution),Budget.big(gas,0n)}

def save(result: Checked, +db: U32, +node: Core.Node, +net: I.Network, +id: String, name: String, root: String, sender: String, expected: String, +block: String, price: I.Octets, +limit: I.Octets, vault: String, asset: String, direction: String) -> IO(Unit):
  Checked{+unsigned,preview,funds,gas} = result
  do IO<Unit>:
    oracle : Maybe<&2,Bool> <- Oracle.context(I.rollup(net),db,node,block)
    q : Fees.Quote <- Oracle.estimate(oracle,db,node,block,id,unsigned,Oracle.size(unsigned),gas,price)
    report : String <- Oracle.check(I.rollup(net),db,node,block,q,[],funds,limit)
    Pay.save(db,net,id,name,root,sender,expected,block,unsigned,limit)
    Store.execute(db,"CREATE TABLE IF NOT EXISTS vault_plans(plan TEXT PRIMARY KEY,vault TEXT,asset TEXT,direction TEXT,preview TEXT)",[])
    Store.execute(db,"INSERT INTO vault_plans VALUES(?,?,?,?,?)",[id,vault,asset,direction,Plan.address(preview)])
    Store.finish(db)
    IO.print(Oracle.output(unsigned,report))

def run(file: String, args: List<String>) -> IO(Unit):
  match args:
    case [+name,port,+id,v,a,+direction,+amount,priority,maximum,budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n,String.length(id)) && Nat.is_le(String.length(id),64n),"Invalid plan ID")
        +r : Bool = String.eq(direction,"redeem")
        Input.check(r || String.eq(direction,"deposit"),usage())
        +vault : String <- ERC.contract(v)
        +asset : String <- ERC.contract(a)
        contract : I.Octets <- Swap.address(vault)
        token : I.Octets <- Swap.address(asset)
        value : Word(256n) <- Input.require(Word(256n),Rules.limit(amount),"Expected decimal base units")
        +x : I.Octets = Bytes.octets(32n,value,[])
        Input.check(String.eq(amount,Amount.decimal(x)) && Bool.not(String.eq(amount,"0")),"Expected positive decimal base units")
        tip : I.Octets <- Pay.number(priority)
        +price : I.Octets <- Pay.number(maximum)
        +limit : I.Octets <- Pay.number(budget)
        +db : U32 <- Store.payment(Store.Standalone{file},name,"evm-sync")
        domain : String <- Store.scalar(db,"SELECT chain||':'||network FROM profiles WHERE name=?",[name])
        +net : I.Network <- E.network(domain)
        +sender : String <- Store.scalar(db,"SELECT lower(address) FROM profiles WHERE name=?",[name])
        owner : I.Octets <- Swap.address(sender)
        +root : String <- Store.scalar(db,"SELECT genesis FROM evm_accounts WHERE name=?",[name])
        +expected : String <- Store.scalar(db,"SELECT nonce FROM evm_accounts WHERE name=?",[name])
        +node : Core.Node <- E.connect(db,net,port,root)
        Vault.lower_bound(Domain.hyper(net),db,node,name)
        +block : String <- Bool.pick(Unit -> IO(String),Domain.hyper(net),_ => E.block(node,"latest"),_ => Store.scalar(db,"SELECT tip FROM evm_accounts WHERE name=?",[name]))(Unit{})
        nonce : I.Octets <- Pay.pending(net,node,sender,expected)
        result : Checked <- simulate(db,node,net,block,sender,Plan.Pins{owner,contract,token,[]},V.Terms{nonce,tip,price,[],r,x},Some{limit})
        save(result,db,node,net,id,name,root,sender,expected,block,price,limit,vault,asset,direction)
    case _: IO.die(Unit,2,usage())
