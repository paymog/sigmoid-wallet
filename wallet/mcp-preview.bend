import Base
import ./mcp-scope.bend as M
import ./mcp-request.bend as Req
import bend-kit-json@0.7.3.3/json.bend as J
import ./result.bend as R
import ./store.bend as Store
import ./plan.bend as Plan
import ./review.bend as Review
import ./preview-read.bend as Preview
import ./prepare.bend as Bitcoin
import ./evm-pay.bend as Evm
import ./token-pay.bend as Token
import ./evm-preview.bend as Eth
import ./sol-pay.bend as Sol
import ./spl-pay.bend as Spl
import ./sol-preview.bend as Solana
import ./hyper-pay.bend as Hyper
import ./units.bend as Units
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def eight(+n: String) -> String:
  +s = String.repeat("0", Nat.sub(9n, String.length(n))) ++ n
  +k = Nat.sub(String.length(s),8n)
  String.take(s,k) ++ "." ++ String.drop(s,k)

def format(arg: M.Argument) -> IO(String):
  match arg:
    case M.Literal{s}: IO.pure(String,s)
    case M.Quantity{s}: Units.encode("evm",s)
    case M.Scale8{s}: IO.pure(String,eight(s))

def arguments(xs: M.Arguments) -> IO(List<String>):
  match xs:
    case []: IO.pure(List<String>,[])
    case h <> t:
      do IO<List<String>>:
        s : String <- format(h)
        rest : List<String> <- arguments(t)
        return s <> rest

def blockhash(i: M.Intent, db: U32, p: String) -> IO(String):
  match i:
    case M.Intent{_,_,M.Sol{_,_,_}}: R.scalar(db,"preview","SELECT hash FROM sol_accounts WHERE name=?",[p])
    case _: IO.pure(String,"")

def prepare(c: M.Command, target: Store.Target, db: U32, +p: String, port: String, cookie: String, id: String) -> IO(Unit):
  match c:
    case M.Btc{args}:
      do IO<Unit>:
        network : String <- R.scalar(db,"preview","SELECT network FROM profiles WHERE name=? AND chain='btc'",[p])
        values : List<String> <- arguments(args)
        Bitcoin.stage(values,target,p,network,port,cookie)
    case M.Native{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Evm.stage(False{},values,target)
    case M.Token{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Token.stage(None{},values,target)
    case M.Lamports{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Sol.stage(values,target)
    case M.Spl{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Spl.stage(values,target)
    case M.Hyper{to,n}:
      do IO<Unit>:
        amount : String <- format(n)
        Hyper.stage(target,p,port,id,to,amount)

def simulation(+db: U32, id: String, saved: Plan.Saved) -> IO(String):
  do IO<String>:
    preview : String <- Preview.read(saved,db,id)
    result : String <- R.scalar(db,"preview","SELECT json_remove(?1->'report','$.plan') WHERE ?1->>'binding'='current'",[preview])
    return "\"simulation\":" ++ result ++ ",\"not_covered\":[\"Untracked balances\",\"State changes before inclusion\",\"Final fees\"]"

type Family is Data:
  Evm{}
  Solana{}
  Bitcoin{}
  Hypercore{}
  UnknownFamily{}

def classify(+s: String) -> Family:
  Bool.pick(Family,String.eq(s,"evm"),Evm{},
  Bool.pick(Family,String.eq(s,"solana"),Solana{},
  Bool.pick(Family,String.eq(s,"bitcoin"),Bitcoin{},
  Bool.pick(Family,String.eq(s,"hypercore"),Hypercore{},UnknownFamily{}))))

def report(family: Family, +db: U32, +id: String, saved: Plan.Saved, file: String, port: String) -> IO(String):
  match family:
    case Evm{}:
      do IO<String>:
        Eth.run(file,id,port)
        simulation(db,id,saved)
    case Solana{}:
      do IO<String>:
        Solana.run(file,id,port)
        simulation(db,id,saved)
    case Bitcoin{}:
      do IO<String>:
        inputs : String <- R.scalar(db,"preview","SELECT json_group_array(json_object('txid',txid,'vout',CAST(vout AS TEXT))) FROM reservations WHERE plan=?",[id])
        return "\"inputs\":" ++ inputs ++ ",\"simulation\":null,\"not_covered\":[\"No Bitcoin simulation\"]"
    case Hypercore{}: IO.pure(String,"\"simulation\":null,\"not_covered\":[\"No HyperCore simulation\"]")
    case _: IO.die(String,1,"Unknown family")

def family(saved: Plan.Saved) -> String:
  Plan.Saved{f,_,_,_,_,_,_} = saved
  f

def owner(saved: Plan.Saved) -> String:
  Plan.Saved{_,p,_,_,_,_,_} = saved
  p

def start(request: +Either<M.Intent,String>, file: String, +db: U32, +p: String, +port: String, cookie: String) -> IO(String):
  match request:
    case Inl{+i}:
      do IO<String>:
        +id : String <- R.scalar(db,"preview","SELECT lower(hex(randomblob(16)))",[])
        hash : String <- blockhash(i,db,p)
        prepare(M.command(i,p,port,id,hash),Store.Standalone{file},db,p,port,cookie,id)
        return id
    case Inr{id}: IO.pure(String,id)

def existing(r: +Either<M.Intent,String>) -> Bool:
  match r:
    case Inr{_}: True{}
    case _: False{}

def public(saved: Plan.Saved, +db: U32) -> IO(String):
  do IO<String>:
    review : String <- Review.render(saved,db)
    R.scalar(db,"preview","SELECT json_remove(?,'$.identity','$.name','$.state')",[review])

def run(+file: String, +p: String, endpoint: M.Endpoint, +request: +Either<M.Intent,String>) -> IO(String):
  M.Endpoint{+port,cookie} = endpoint
  do IO<String>:
    +db : U32 <- R.sql(U32,"preview",SQL.db.open(file))
    +id : String <- start(request,file,db,p,port,cookie)
    +saved : Plan.Saved <- Plan.load(db,"preview",id)
    R.require(String.eq(owner(saved),p),"preview","not_found","No payment")
    +f : String = family(saved)
    R.require(Bool.not(existing(request)) || String.eq(f,"evm") || String.eq(f,"solana"),"","unsupported","No simulation for this chain")
    public : String <- public(saved,db)
    details : String <- report(classify(f),db,id,saved,file,port)
    R.sql(Unit,"preview",SQL.db.close(db))
    return R.encode(R.Success{"preview","{\"saved\":false,\"reserved\":false,\"review\":" ++ public ++ "," ++ details ++ "}"})


def previous(id: String, db: U32, p: String, key: String) -> IO(Maybe<&2,Req.Binding>):
  match id:
    case SNil{}: IO.pure(Maybe<&2,Req.Binding>,None{})
    case plan:
      do IO<Maybe<&2,Req.Binding>>:
        text : String <- Store.scalar(db,"SELECT intent FROM agent_requests WHERE profile=? AND request=?",[p,key])
        return Some{Req.Binding{text,plan}}

def save(action: Req.Action, +db: U32, +p: String, endpoint: M.Endpoint, +key: String, +i: M.Intent) -> IO(String):
  match action:
    case Req.Refuse{}: IO.die(String,1,"Request intent conflict")
    case Req.Return{id}: IO.pure(String,id)
    case Req.Create{}:
      M.Endpoint{+port,cookie} = endpoint
      do IO<String>:
        +id : String <- Plan.digest(J.utf8(Req.frame(p,key)),"prepare_payment")
        tables : String <- Store.scalar(db,"SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'",[])
        family : String <- Store.scalar(db,Plan.families(tables),[id])
        R.require(String.is_empty(family),"","conflict","Plan name already used")
        hash : String <- blockhash(i,db,p)
        prepare(M.command(i,p,port,id,hash),Store.Transaction{db},db,p,port,cookie,id)
        Store.execute(db,"INSERT INTO agent_requests(profile,request,plan,intent) VALUES(?,?,?,?)",[p,key,id,Req.encode(i)])
        return id

def state(saved: Plan.Saved) -> String:
  Plan.Saved{_,_,s,_,_,_,_} = saved
  s

def persist(file: String, +p: String, endpoint: M.Endpoint, +key: String, +i: M.Intent) -> IO(String):
  do IO<String>:
    # A duplicate can arrive while the first worker is waiting for its node.
    +db : U32 <- Store.acquire(file,29000)
    found : String <- Store.scalar(db,"SELECT CAST(count(*) AS TEXT) FROM profiles WHERE name=?",[p])
    R.require(String.eq(found,"1"),"","not_found","Missing granted profile")
    Store.execute(db,"CREATE TABLE IF NOT EXISTS agent_requests(profile TEXT NOT NULL,request TEXT NOT NULL,plan TEXT NOT NULL UNIQUE,intent TEXT NOT NULL,PRIMARY KEY(profile,request))",[])
    plan : String <- Store.scalar(db,"SELECT coalesce((SELECT plan FROM agent_requests WHERE profile=? AND request=?),'')",[p,key])
    prior : Maybe<&2,Req.Binding> <- previous(plan,db,p,key)
    +id : String <- save(Req.decide(prior,i),db,p,endpoint,key,i)
    +saved : Plan.Saved <- Plan.load(db,"prepare_payment",id)
    R.require(String.eq(owner(saved),p),"prepare_payment","not_found","No payment")
    review : String <- public(saved,db)
    Store.finish(db)
    return R.encode(R.Success{"prepare_payment","{\"profile\":" ++ R.quote(p) ++ ",\"plan\":" ++ R.quote(id) ++ Plan.facts(state(saved)) ++ ",\"review\":" ++ review ++ "}"})
