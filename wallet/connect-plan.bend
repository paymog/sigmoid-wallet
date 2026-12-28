import Base
import ./connect-call.bend as C
import ./connect-request.bend as Q
import ./connect-session.bend as S
import ./connect-relay.bend as L
import ./connect-crypto.bend as K
import ./store.bend as Store
import ./plan.bend as Plan
import ./evm-pay.bend as Pay
import ./token-pay.bend as Token
import ./evm-reserve.bend as Reserve
import ../evm/intent.bend as I
import ../evm/wire.bend as Wire
import ../amount.bend as Amount
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json

type Record is Data:
  Record{session: String, topic: String, id: String, profile: String, origin: String, review: String, digest: String, request: Q.Request}

def network(+chain: String,nets: List<&2,I.Network>) -> IO(I.Network):
  match nets:
    case []: IO.die(I.Network,1,"Unknown network")
    case +net <> rest:
      do IO<I.Network>:
        name : String <- S.network(Some{net})
        Bool.pick(Unit -> IO(I.Network),String.eq(name,chain),_ => IO.pure(I.Network,net),_ => network(chain,rest))(Unit{})

def record(+db: U32,+session: String,+id: String,+doc: String) -> IO(Record):
  do IO<Record>:
    +topic : String <- L.sql(db,"SELECT topic FROM sessions WHERE id=? AND status='active' AND expiry>unixepoch()",[session])
    +profile : String <- L.sql(db,"SELECT profile FROM sessions WHERE id=?",[session])
    +chain : String <- L.sql(db,"SELECT chain FROM sessions WHERE id=?",[session])
    +account : String <- L.sql(db,"SELECT account FROM sessions WHERE id=?",[session])
    +origin : String <- L.sql(db,"SELECT json_quote(substr(json_extract(doc,'$.params.proposer.metadata.name'),1,80)) FROM sessions WHERE id=?",[session])
    net : I.Network <- network(chain,I.supported())
    method : String <- L.get(db,doc,"params.request.method")
    +request : Q.Request <- Q.parse(db,method,net,account,doc)
    +review : String = "Application (unverified): " ++ S.safe(origin) ++ "\nSession " ++ session ++ ", request " ++ id ++ "\n" ++ chain ++ " " ++ account ++ "\n" ++ Q.describe(request)
    frame : String <- L.sql(db,"SELECT json_array(?,?,?,?,?)",[topic,profile,origin,review,doc])
    digest : String <- Plan.digest(Json.utf8(frame),"connect")
    return Record{session,topic,id,profile,origin,review,digest,request}

def save(+db: U32,+doc: String,r: Record) -> IO(Unit):
  Record{+session,_,+id,_,origin,+review,digest,_} = r
  do IO<Unit>:
    L.exec(db,"INSERT INTO seen VALUES(?,?)",[session,id])
    L.exec(db,"INSERT INTO requests VALUES(?,?,?,?,?,?)",[session,id,origin,doc,review,digest])
    L.exec(db,"COMMIT",[])
    IO.print("Request recorded.\n" ++ review)

def list(db: U32) -> IO(Unit):
  do IO<Unit>:
    text : String <- L.sql(db,"SELECT coalesce(group_concat(review||char(10)||'Expires '||json_extract(doc,'$.params.request.expiryTimestamp'),char(10)),'No requests') FROM requests",[])
    IO.print(text)

type Limits is Data:
  Limits{port: String, tip: String, cap: String, budget: String}

def token(+grant: Bool,+db: U32,+profile: String,id: String,fees: Limits,t: I.Octets,to: I.Octets,+units: I.Octets) -> IO(Unit):
  Limits{port,tip,cap,budget} = fees
  +contract = Q.hex(t)
  do IO<Unit>:
    asset : String <- Store.scalar(db,"SELECT id FROM erc20 WHERE name=? AND contract=? ORDER BY id LIMIT 1",[profile,contract])
    value : String = Bool.pick(String,grant,Amount.decimal(units),Pay.quantity(Wire.trim_zero(units)))
    Token.stage(Bool.pick(Maybe<&2,String>,grant,Some{contract},None{}),[profile,port,id,asset,Q.hex(to),value,tip,cap,budget],Store.Transaction{db})

def stage(p: C.Payment,db: U32,profile: String,id: String,fees: Limits) -> IO(Unit):
  match p:
    case C.Native{to,v}:
      Limits{port,tip,cap,budget} = fees
      Pay.stage(False{},[profile,port,id,Q.hex(to),Pay.quantity(v),tip,cap,budget],Store.Transaction{db})
    case C.Transfer{t,to,u}: token(False{},db,profile,id,fees,t,to,u)
    case C.Approve{t,to,u}: token(True{},db,profile,id,fees,t,to,u)

def create(+db: U32,p: C.Payment,profile: String,+plan: String,fees: Limits,topic: String,session: String,id: String,origin: String,digest: String) -> IO(Unit):
  do IO<Unit>:
    stage(p,db,profile,plan,fees)
    Store.execute(db,"INSERT INTO connect_plans SELECT ?,?,?,?,?,id,raw FROM evm_plans WHERE id=?",[topic,session,id,origin,digest,plan])

def prefix(p: C.Payment) -> String:
  match p:
    case C.Native{_,_}: "0x"
    case C.Transfer{_,_,_}: "erc20:0x"
    case C.Approve{_,_,_}: "approve:0x"

def verify(+i: C.Intent,+saved: String) -> IO(Unit):
  C.Intent{_,_,p} = i
  do IO<Unit>:
    +tag : String = prefix(p)
    L.check(String.starts_with(saved,tag),"Wrong saved payment kind")
    +raw : I.Octets <- Input.require(I.Octets,D.hex(String.drop(saved,String.length(tag))),"Invalid saved payment")
    local : C.Fees <- Input.accepted(C.Fees,C.local(raw))
    L.check(I.equal_bytes(raw,C.packet(i,local)),"Saved payment differs from the request")

def payment(+db: U32,r: Record,+i: C.Intent,fees: Limits) -> IO(String):
  Record{session,+topic,+id,+profile,origin,_,+digest,_} = r
  C.Intent{net,sender,p} = i
  do IO<String>:
    +plan : String <- Plan.digest(Json.utf8(topic ++ ":" ++ id),"connect")
    Store.execute(db,"CREATE TABLE IF NOT EXISTS connect_plans(topic TEXT,session INTEGER,request TEXT,origin TEXT,digest TEXT,plan TEXT UNIQUE,raw TEXT,PRIMARY KEY(topic,request))",[])
    tables : String <- Store.scalar(db,"SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'",[])
    +family : String <- Store.scalar(db,Plan.families(tables),[plan])
    Bool.pick(Unit -> IO(Unit),String.is_empty(family),_ => create(db,p,profile,plan,fees,topic,session,id,origin,digest),_ => L.check(String.eq(family,"evm"),"Plan name conflict"))(Unit{})
    +saved : String <- Store.scalar(db,"SELECT e.raw FROM evm_plans e JOIN connect_plans c ON e.id=c.plan WHERE e.id=? AND e.name=? AND e.sender=? AND e.chain_id=? AND e.raw=c.raw AND c.digest=? AND c.topic=? AND c.request=?",[plan,profile,sender,Reserve.chain(net),digest,topic,id])
    verify(i,saved)
    return "Unsigned plan: " ++ plan

def prepare(db: U32,args: List<String>,+r: Record) -> IO(String):
  match args r:
    case [port,tip,cap,budget] Record{_,_,_,_,_,_,_,Q.Send{i}}:
      payment(db,r,i,Limits{port,tip,cap,budget})
    case [flag,contract,file] Record{_,_,_,_,_,_,_,Q.Ballot{text,claim,_,_}}:
      do IO<String>:
        L.check(String.eq(flag,"--governor"),"Supply --governor ADDRESS FILE")
        pin : I.Octets <- Q.pin(contract)
        L.check(I.equal_bytes(pin,claim),"Wrong governor")
        _ : U32 <- IO.try(U32,K.wc.ballot(file,text))
        return "Unsigned ballot saved for sigmoid vote."
    case _ _: IO.die(String,2,"Expected PORT PRIORITY MAX_FEE GAS_BUDGET or --governor ADDRESS FILE")

def checked(+db: U32,+session: String,+id: String,file: String,args: List<String>,+r: Record) -> IO(Unit):
  Record{_,_,_,+profile,origin,+review,digest,_} = r
  do IO<Unit>:
    _ : String <- L.sql(db,"SELECT id FROM requests WHERE session=? AND id=? AND digest=? AND origin=? AND review=?",[session,id,digest,origin,review])
    +wallet : U32 <- Store.open(file)
    name : String <- Store.scalar(wallet,"SELECT chain||':'||network FROM profiles WHERE name=?",[profile])
    chain : String <- S.network(I.lookup(name))
    account : String <- Store.scalar(wallet,"SELECT lower(address) FROM profiles WHERE name=?",[profile])
    _ : String <- L.sql(db,"SELECT s.id FROM sessions s JOIN requests r ON s.id=r.session WHERE s.id=? AND r.id=? AND s.chain=? AND s.account=? AND s.expiry>unixepoch() AND json_extract(r.doc,'$.params.request.expiryTimestamp')>unixepoch()",[session,id,chain,account])
    IO.print(review)
    result : String <- prepare(wallet,args,r)
    Store.finish(wallet)
    L.exec(db,"COMMIT",[])
    IO.print(result ++ "\n" ++ review)

def run(+db: U32,+session: String,+id: String,file: String,args: List<String>) -> IO(Unit):
  do IO<Unit>:
    L.exec(db,"BEGIN IMMEDIATE",[])
    doc : String <- L.sql(db,"SELECT doc FROM requests WHERE session=? AND id=? AND json_extract(doc,'$.params.request.expiryTimestamp')>unixepoch()",[session,id])
    r : Record <- record(db,session,id,doc)
    checked(db,session,id,file,args,r)
