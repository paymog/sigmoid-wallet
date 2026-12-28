import Base
import ./wallet/connect-answer.bend as A
import ./wallet/connect.bend as C
import ./wallet/connect-relay.bend as L
import ./wallet/connect-session.bend as S
import ./wallet/connect-plan.bend as P
import bend-kit-websocket@0.5.1.0/websocket.bend as WS
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

type Session is Data:
  Session{id: String,topic: String,key: String,grant: C.Grant}

def live(d: C.Decision) -> Bool:
  C.Decision{_,C.State{ended,_}} = d
  Bool.not(ended)

def active(+db: U32,+id: String) -> IO(Session):
  do IO<Session>:
    topic : String <- L.sql(db,"SELECT topic FROM sessions WHERE id=? AND status='active'",[id])
    key : String <- L.sql(db,"SELECT secret FROM sessions WHERE id=?",[id])
    chain : String <- L.sql(db,"SELECT chain FROM sessions WHERE id=?",[id])
    account : String <- L.sql(db,"SELECT account FROM sessions WHERE id=?",[id])
    choice : String <- L.sql(db,"SELECT methods FROM sessions WHERE id=?",[id])
    m : C.Methods <- S.methods(choice)
    end : String <- L.sql(db,"SELECT expiry FROM sessions WHERE id=?",[id])
    expiry : U32 <- L.decimal(end)
    +g : C.Grant = C.Grant{chain,account,m,expiry}
    now : U32 <- L.now(db)
    L.check(live(C.step(g,C.State{False{},[]},C.Tick{now})),"Expired session")
    return Session{id,topic,key,g}

def end(db: U32,session: String,g: C.Grant) -> IO(Unit):
  do IO<Unit>:
    L.check(Bool.not(live(C.step(g,C.State{False{},[]},C.Revoke{}))),"Revocation failed")
    L.exec(db,"UPDATE sessions SET status='revoked',secret=NULL WHERE id=?",[session])
    IO.print("Session closed")

def persist(+db: U32,session: String,+doc: String,decision: C.Decision) -> IO(Unit):
  match decision:
    case C.Decision{True{},C.State{False{},id <> _}}:
      do IO<Unit>:
        r : P.Record <- P.record(db,session,id,doc)
        P.save(db,doc,r)
    case _: IO.die(Unit,1,"Request refused")

def request(+db: U32,+session: String,g: C.Grant,+doc: String,+id: String) -> IO(Unit):
  do IO<Unit>:
    L.exec(db,"BEGIN IMMEDIATE",[])
    chain : String <- L.get(db,doc,"params.chainId")
    +method : String <- L.get(db,doc,"params.request.method")
    L.check(C.member(method,C.methods(C.Both{})),"Unsupported request method")
    shape : String <- L.sql(db,"SELECT NOT EXISTS(SELECT 1 FROM json_each(?1,'$.params.request') WHERE key NOT IN ('method','params','expiryTimestamp'))",[doc])
    L.check(String.eq(shape,"1"),"Unexpected request field")
    account : String <- L.sql(db,"SELECT lower(CASE json_extract(?1,'$.params.request.method') WHEN 'eth_sendTransaction' THEN " ++
      "json_extract(?1,'$.params.request.params[0].from') WHEN 'eth_signTypedData_v4' THEN json_extract(?1,'$.params.request.params[0]') END) " ++
      "WHERE json_type(?1,'$.params.request.expiryTimestamp')='integer' AND json_type(?1,'$.params.request.params')='array' AND " ++
      "((json_extract(?1,'$.params.request.method')='eth_sendTransaction' AND json_array_length(?1,'$.params.request.params')=1 AND " ++
      "json_type(?1,'$.params.request.params[0]')='object' AND json_type(?1,'$.params.request.params[0].from')='text') OR (json_extract(?1,'$.params.request.method')='eth_signTypedData_v4' AND " ++
      "json_array_length(?1,'$.params.request.params')=2 AND json_type(?1,'$.params.request.params[0]')='text'))",[doc])
    end : String <- L.get(db,doc,"params.request.expiryTimestamp")
    expiry : U32 <- L.decimal(end)
    # Only membership of this ID affects the step. Keep the full set in the indexed table.
    +seen : String <- L.sql(db,"SELECT coalesce((SELECT id FROM seen WHERE session=? AND id=?),'')",[session,id])
    ids : C.Names = Bool.pick(C.Names,String.is_empty(seen),[],[seen])
    now : U32 <- L.now(db)
    persist(db,session,doc,C.step(g,C.State{False{},ids},C.Request{now,expiry,id,chain,account,method}))

def handle(db: U32,session: String,g: C.Grant,doc: String,id: String,method: String) -> IO(Unit):
  match method:
    case "wc_sessionRequest": request(db,session,g,doc,id)
    case "wc_sessionDelete": end(db,session,g)
    case _: IO.die(Unit,1,"Unsupported session message")

def listen(+db: U32,relay: L.Relay,s: Session,seconds: String) -> IO(Unit):
  Session{session,topic,key,g} = s
  do IO<Unit>:
    +n : U32 <- L.decimal(seconds)
    L.check(U32.is_lt(0,n) && U32.is_le(n,15),"Listen for 1 to 15 seconds")
    +doc : String <- L.receive(db,relay,topic,key,U32.mul(n,1000),False{})
    id : String <- S.rpc_id(db,doc)
    method : String <- L.get(db,doc,"method")
    handle(db,session,g,doc,id,method)

def revoke(+db: U32,relay: L.Relay,s: Session) -> IO(Unit):
  Session{id,topic,key,+g} = s
  C.Grant{_,_,_,expiry} = g
  do IO<Unit>:
    end(db,id,g)
    c : WS.Conn <- L.dial(db,relay)
    last : WS.Conn <- L.publish(db,c,topic,key,L.rpc("3","wc_sessionDelete","{\"code\":6000,\"message\":\"User disconnected\"}"),"1112",expiry)
    WS.shutdown(last)

def usage() -> String:
  "Usage: sigmoid-connect STORE list | requests\n       sigmoid-connect STORE prepare SESSION REQUEST WALLET PORT PRIORITY MAX_FEE GAS_BUDGET\n       sigmoid-connect STORE prepare SESSION REQUEST WALLET --governor ADDRESS FILE\n       sigmoid-connect STORE --relay URL [--project ID] COMMAND\npair (read URI on stdin) | approve ID WALLET PROFILE METHODS [UNIX_EXPIRY] | reject ID | listen ID SECONDS | revoke ID\nanswer SESSION REQUEST WALLET | vote SESSION REQUEST SIGNATURE | refuse SESSION REQUEST | resend SESSION REQUEST\nMETHODS: eth_sendTransaction, eth_signTypedData_v4 or both separated by a comma. Default expiry: one day."

def invalid() -> IO(Unit):
  IO.die(Unit,2,usage())

def approve(+db: U32,relay: L.Relay,args: List<String>,expiry: String) -> IO(Unit):
  match args:
    case [id,file,profile,methods]:
      do IO<Unit>:
        p : S.Pending <- S.pending(db,id)
        S.approve(db,relay,p,file,profile,methods,expiry)
    case _: invalid()

def dispatch(+db: U32,relay: L.Relay,args: List<String>,cmd: String) -> IO(Unit):
  match args cmd:
    case [] "pair": S.pair(db,relay)
    case [id,file,profile,m,expiry] "approve": approve(db,relay,[id,file,profile,m],expiry)
    case rest "approve": approve(db,relay,rest,"")
    case [id] "reject":
      do IO<Unit>:
        p : S.Pending <- S.pending(db,id)
        S.reject(db,relay,p,"{\"code\":5000,\"message\":\"User rejected\"}")
    case [id,seconds] "listen":
      do IO<Unit>:
        s : Session <- active(db,id)
        listen(db,relay,s,seconds)
    case [session,id,file] "answer": A.run(db,relay,session,id,A.Payment{file})
    case [session,id,file] "vote": A.run(db,relay,session,id,A.Vote{file})
    case [session,id] "refuse": A.run(db,relay,session,id,A.Rejection{})
    case [session,id] "resend": A.run(db,relay,session,id,A.Resend{})
    case [id] "revoke":
      do IO<Unit>:
        s : Session <- active(db,id)
        revoke(db,relay,s)
    case _ _: invalid()

def project(db: U32,url: String,cmd: String,has: Bool,xs: List<String>) -> IO(Unit):
  match has xs:
    case True{} id <> name <> rest: dispatch(db,L.Relay{url,id},rest,name)
    case False{} rest: dispatch(db,L.Relay{url,""},rest,cmd)
    case _ _: invalid()

def local(db: U32,cmd: String,args: List<String>) -> IO(Unit):
  match cmd args:
    case "list" Nil{}: S.list(db)
    case "requests" Nil{}: P.list(db)
    case "prepare" session <> id <> file <> rest: P.run(db,session,id,file,rest)
    case "--relay" url <> +name <> rest: project(db,url,name,String.eq(name,"--project"),rest)
    case _ _: invalid()

def run(xs: List<String>) -> IO(Unit):
  match xs:
    case [_,arg]: Bool.pick(Unit -> IO(Unit),String.eq(arg,"--help"),_ => IO.print(usage()),_ => invalid())(Unit{})
    case _ <> file <> cmd <> rest:
      do IO<Unit>:
        +db : U32 <- S.store(file)
        local(db,cmd,rest)
        IO.try(Unit,SQL.db.close(db))
    case _: invalid()

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
