import Base
import ./mcp-scope.bend as M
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

def prepare(c: M.Command, file: String, db: U32, +p: String, port: String, cookie: String, id: String) -> IO(Unit):
  match c:
    case M.Btc{args}:
      do IO<Unit>:
        network : String <- R.scalar(db,"preview","SELECT network FROM profiles WHERE name=? AND chain='btc'",[p])
        values : List<String> <- arguments(args)
        Bitcoin.run(values,file,p,network,port,cookie)
    case M.Native{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Evm.run(False{},values,file)
    case M.Token{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Token.run(None{},values,file)
    case M.Lamports{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Sol.run(values,file)
    case M.Spl{args}:
      do IO<Unit>:
        values : List<String> <- arguments(args)
        Spl.run(values,file)
    case M.Hyper{to,n}:
      do IO<Unit>:
        amount : String <- format(n)
        Hyper.run(file,p,port,id,to,amount)

def simulate(family: String, file: String, id: String, port: String) -> IO(Unit):
  match family:
    case "evm": Eth.run(file,id,port)
    case "solana": Solana.run(file,id,port)
    case _: IO.pure(Unit,Unit{})

def report(family: String, +db: U32, id: String, saved: Plan.Saved) -> IO(String):
  match family:
    case "bitcoin":
      do IO<String>:
        inputs : String <- R.scalar(db,"preview","SELECT json_group_array(json_object('txid',txid,'vout',CAST(vout AS TEXT))) FROM reservations WHERE plan=?",[id])
        return "\"inputs\":" ++ inputs ++ ",\"simulation\":null,\"not_covered\":[\"No Bitcoin simulation\"]"
    case "hypercore": IO.pure(String,"\"simulation\":null,\"not_covered\":[\"No HyperCore simulation\"]")
    case _:
      do IO<String>:
        preview : String <- Preview.read(saved,db,id)
        result : String <- R.scalar(db,"preview","SELECT json_remove(?1->'report','$.plan') WHERE ?1->>'binding'='current'",[preview])
        return "\"simulation\":" ++ result ++ ",\"not_covered\":[\"Untracked balances\",\"State changes before inclusion\",\"Final fees\"]"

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
        prepare(M.command(i,p,port,id,hash),file,db,p,port,cookie,id)
        return id
    case Inr{id}: IO.pure(String,id)

def existing(r: +Either<M.Intent,String>) -> Bool:
  match r:
    case Inr{_}: True{}
    case _: False{}

def run(+file: String, +p: String, endpoint: M.Endpoint, +request: +Either<M.Intent,String>) -> IO(String):
  M.Endpoint{+port,cookie} = endpoint
  do IO<String>:
    +db : U32 <- R.sql(U32,"preview",SQL.db.open(file))
    +id : String <- start(request,file,db,p,port,cookie)
    +saved : Plan.Saved <- Plan.load(db,"preview",id)
    R.require(String.eq(owner(saved),p),"preview","not_found","No payment")
    +f : String = family(saved)
    R.require(Bool.not(existing(request)) || String.eq(f,"evm") || String.eq(f,"solana"),"","unsupported","No simulation for this chain")
    review : String <- Review.render(saved,db)
    public : String <- R.scalar(db,"preview","SELECT json_remove(?,'$.identity','$.name','$.state')",[review])
    simulate(f,file,id,port)
    details : String <- report(f,db,id,saved)
    R.sql(Unit,"preview",SQL.db.close(db))
    return R.encode(R.Success{"preview","{\"saved\":false,\"reserved\":false,\"review\":" ++ public ++ "," ++ details ++ "}"})
