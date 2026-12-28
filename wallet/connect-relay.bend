import Base
import ./connect-crypto.bend as K
import ./result.bend as R
import bend-kit-websocket@0.5.1.0/websocket.bend as WS
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-json@0.7.3.3/json.bend as J
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def check(ok: Bool,why: String) -> IO(Unit):
  R.require(ok,"","",why)

def sql(db: U32,query: String,args: List<&2,String>) -> IO(String):
  R.scalar(db,"connect","WITH result(v) AS (" ++ query ++ ") SELECT CAST(v AS TEXT) FROM result",args)

def exec(db: U32,query: String,args: List<&2,String>) -> IO(Unit):
  do IO<Unit>:
    +stmt : U32 <- IO.try(U32,SQL.stmt.prepare(db,query))
    R.bind(args,"connect",stmt,1)
    _ : Bool <- IO.try(Bool,SQL.stmt.step(stmt))
    IO.try(Unit,SQL.stmt.finalize(stmt))

def number(raw: String,n: Maybe<&2,U32>) -> IO(U32):
  match n:
    case Some{+i}:
      do IO<U32>:
        check(String.eq(raw,U32.show(i)),"Invalid number")
        return i
    case None{}: IO.die(U32,1,"Invalid number")

def decimal(+s: String) -> IO(U32):
  number(s,U32.read(s))

def now(db: U32) -> IO(U32):
  do IO<U32>:
    t : String <- sql(db,"SELECT strftime('%s','now')",[])
    decimal(t)

def parsed(m: Maybe<&1,J.Val>) -> IO(String):
  match m:
    case Some{J.Obj{xs}}: IO.pure(String,R.unicode(J.encode.bytes(J.Obj{xs})))
    case _: IO.die(String,1,"Invalid message")

def json(raw: String) -> IO(String):
  parsed(J.parse.strict.unique.bytes(Bytes.from_string(raw),16))

def get(db: U32,doc: String,path: String) -> IO(String):
  sql(db,"SELECT coalesce(json_extract(?,'$." ++ path ++ "'),'')",[doc])

type Relay is Data:
  Relay{url: String, project: String}

def address(xs: List<&2,String>,tls: Bool) -> IO(String & String):
  match xs:
    case [host]: IO.pure(String & String,(host,Bool.pick(String,tls,"443","80")))
    case [host,port]: IO.pure(String & String,(host,port))
    case _: IO.die(String & String,1,"Invalid relay")

def connect(a: String & String,+tls: Bool,+url: String,+project: String,+db: U32) -> IO(WS.Conn):
  (+host,p) = a
  do IO<WS.Conn>:
    +port : U32 <- decimal(p)
    check(U32.is_lt(0,port) && U32.is_le(port,65535) && WS.visible(host) && Bool.not(String.is_empty(host)) && (tls || String.eq(host,"127.0.0.1")) && (String.is_empty(project) || R.public(project,128n)),"Use wss://HOST[:PORT] or ws://127.0.0.1:PORT")
    ip : String <- IO.try(String,K.wc.resolve(host))
    seed : String <- sql(db,"SELECT seed FROM identity",[])
    t : U32 <- now(db)
    jwt : String <- K.token(seed,url,t)
    suffix : String = Bool.pick(String,String.is_empty(project),"","&projectId=" ++ project)
    IO.try(WS.Conn,WS.connect(ip,port,host,"/?auth=" ++ jwt ++ suffix,tls,65536,5000))

def dial(db: U32,relay: Relay) -> IO(WS.Conn):
  Relay{+url,project} = relay
  +tls = String.starts_with(url,"wss://")
  do IO<WS.Conn>:
    check(tls || String.starts_with(url,"ws://"),"Invalid relay scheme")
    a : String & String <- address(String.split(String.drop(url,Bool.pick(Nat,tls,6n,5n)),':'),tls)
    connect(a,tls,url,project,db)

def sent(pair: WS.Conn & Result<&1,&1,U32 & String,Unit>) -> IO(WS.Conn):
  (c,r) = pair
  match r:
    case Done{_}: IO.pure(WS.Conn,c)
    case Fail{_}: IO.die(WS.Conn,1,"Relay send failed")

def send(c: WS.Conn,body: String) -> IO(WS.Conn):
  do IO<WS.Conn>:
    pair : WS.Conn & Result<&1,&1,U32 & String,Unit> <- WS.send(c,True{},1,Bytes.from_string(body),5000)
    sent(pair)

def incoming(pair: WS.Conn & Result<&1,&1,U32 & String,WS.Incoming>) -> IO(WS.Conn & String):
  (c,r) = pair
  match r:
    case Done{WS.TextMessage{b}}:
      do IO<WS.Conn & String>:
        doc : String <- json(Bytes.to_string(b))
        return (c,doc)
    case _: IO.die(WS.Conn & String,1,"Relay closed or timed out")

def read(c: WS.Conn,ms: U32) -> IO(WS.Conn & String):
  do IO<WS.Conn & String>:
    pair : WS.Conn & Result<&1,&1,U32 & String,WS.Incoming> <- WS.recv(c,ms)
    incoming(pair)

def rpc(id: String,method: String,params: String) -> String:
  "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"method\":" ++ R.quote(method) ++ ",\"params\":" ++ params ++ "}"

def confirmed(+db: U32,pair: WS.Conn & String) -> IO(WS.Conn):
  (c,doc) = pair
  do IO<WS.Conn>:
    ok : String <- sql(db,"SELECT coalesce(json_extract(?1,'$.id')=1 AND json_type(?1,'$.result')='true' AND json_type(?1,'$.error') IS NULL,0)",[doc])
    check(String.eq(ok,"1"),"Relay did not confirm publication")
    return c

def encrypted(+db: U32,c: WS.Conn,topic: String,msg: String,tag: String,+expiry: U32) -> IO(WS.Conn):
  do IO<WS.Conn>:
    +t : U32 <- now(db)
    check(U32.is_lt(t,expiry),"Expired")
    +ttl : U32 = U32.sub(expiry,t)
    next : WS.Conn <- send(c,rpc("1","irn_publish","{\"topic\":" ++ R.quote(topic) ++ ",\"message\":" ++ R.quote(msg) ++ ",\"ttl\":" ++ U32.show(Bool.pick(U32,U32.is_lt(ttl,300),ttl,300)) ++ ",\"tag\":" ++ tag ++ ",\"prompt\":false}"))
    pair : WS.Conn & String <- read(next,5000)
    confirmed(db,pair)

def publish(+db: U32,c: WS.Conn,topic: String,secret: String,body: String,tag: String,+expiry: U32) -> IO(WS.Conn):
  do IO<WS.Conn>:
    msg : String <- K.seal(secret,body)
    encrypted(db,c,topic,msg,tag,expiry)

type Watch is Data:
  Watch{db: U32, topic: String, secret: String, pairing: Bool, start: U32, limit: U32}

def Queue() -> Data:
  List<&2,String>

type Progress is Type:
  Poll{conn: WS.Conn, queue: Queue, skipped: U32}
  Found{body: String, skipped: U32}
  Stopped{skipped: U32}

def object(v: Maybe<&1,J.Val>) -> String:
  match v:
    case Some{J.Obj{xs}}: R.unicode(J.encode.bytes(J.Obj{xs}))
    case _: "{}"

def budget() -> Nat:
  32n

def messages(fuel: Nat,xs: List<&1,J.Val>) -> Queue:
  match fuel xs:
    case 1n+k h <> t: object(J.unique.parsed(Some{h})) <> messages(k,t)
    case _ _: []

def batch(m: Maybe<&1,J.Val>) -> Queue:
  match m:
    case Some{J.Arr{xs}}: messages(budget(),xs)
    case v: [object(J.unique.parsed(v))]

def relevant(+db: U32,secret: String,pairing: Bool,raw: String) -> IO(String):
  do IO<String>:
    +body : String = object(J.parse.strict.unique.bytes(Bytes.from_string(raw),16))
    wanted : String = Bool.pick(String,pairing,"='wc_sessionPropose'"," IN ('wc_sessionRequest','wc_sessionDelete')")
    ok : String <- sql(db,"SELECT coalesce(instr(lower(?1),'\\u0000')=0 AND instr(lower(?1),'wc:')=0 " ++
      "AND instr(lower(?1),lower(?2))=0 AND json_extract(?1,'$.jsonrpc')='2.0' AND json_type(?1,'$.params')='object' " ++
      "AND json_type(?1,'$.id')='integer' AND json_extract(?1,'$.method')" ++ wanted ++ ",0)",[body,secret])
    return Bool.pick(String,String.eq(ok,"1"),body,"")

def receipt(c: WS.Conn,+id: String) -> IO(WS.Conn):
  match id:
    case SNil{}: IO.pure(WS.Conn,c)
    case _: send(c,"{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":true}")

def decision(c: WS.Conn,queue: Queue,+skipped: U32,+body: String) -> IO(Progress):
  match body:
    case SNil{}: IO.pure(Progress,Poll{c,queue,U32.add(skipped,1)})
    case _:
      do IO<Progress>:
        WS.shutdown(c)
        return Found{body,skipped}

# A receipt retires the relay delivery, not the peer's request. Send it even for junk.
def delivery(w: Watch,c: WS.Conn,+doc: String,tail: Queue,skipped: U32) -> IO(Progress):
  Watch{+db,topic,+secret,pairing,_,_} = w
  do IO<Progress>:
    +id : String <- sql(db,"SELECT CASE WHEN json_extract(?1,'$.method')='irn_subscription' AND " ++
      "json_type(?1,'$.id') IN ('integer','text') THEN ?1 -> 'id' ELSE '' END",[doc])
    next : WS.Conn <- receipt(c,id)
    msg : String <- sql(db,"SELECT CASE WHEN ?3<>'' AND json_extract(?1,'$.jsonrpc')='2.0' " ++
      "AND json_extract(?1,'$.params.data.topic')=?2 AND json_type(?1,'$.params.data.message')='text' " ++
      "THEN json_extract(?1,'$.params.data.message') ELSE '' END",[doc,topic,id])
    raw : String <- K.open(secret,msg)
    body : String <- relevant(db,secret,pairing,raw)
    decision(next,tail,skipped,body)

def consume(w: Watch,c: WS.Conn,queue: Queue,skipped: U32) -> IO(Progress):
  match queue:
    case []: IO.pure(Progress,Poll{c,[],U32.add(skipped,1)})
    case h <> t: delivery(w,c,h,t,skipped)

def frame(w: Watch,pair: WS.Conn & Result<&1,&1,U32 & String,WS.Incoming>,skipped: U32) -> IO(Progress):
  (c,result) = pair
  match result:
    case Done{WS.TextMessage{b}}: consume(w,c,batch(J.parse.strict.bytes(b,16)),skipped)
    case Done{WS.Pong{_}}: IO.pure(Progress,Poll{c,[],U32.add(skipped,1)})
    case Done{WS.Binary{_}}: IO.pure(Progress,Poll{c,[],U32.add(skipped,1)})
    case _:
      do IO<Progress>:
        WS.shutdown(c)
        return Stopped{skipped}

def advance(w: Watch,c: WS.Conn,expired: Bool,queue: Queue,skipped: U32,ms: U32) -> IO(Progress):
  match expired queue:
    case True{} _:
      do IO<Progress>:
        WS.shutdown(c)
        return Stopped{skipped}
    case False{} Nil{}:
      do IO<Progress>:
        pair : WS.Conn & Result<&1,&1,U32 & String,WS.Incoming> <- WS.recv(c,ms)
        frame(w,pair,skipped)
    case False{} h <> t: delivery(w,c,h,t,skipped)

def poll(+w: Watch,c: WS.Conn,queue: Queue,skipped: U32) -> IO(Progress):
  Watch{_,_,_,_,start,+limit} = w
  do IO<Progress>:
    t : U32 <- IO.try(U32,K.wc.millis())
    +elapsed : U32 = U32.sub(t,start)
    advance(w,c,U32.is_le(limit,elapsed),queue,skipped,U32.sub(limit,elapsed))

def stopped(skipped: U32) -> IO(String):
  IO.die(String,1,"No matching message. Skipped: " ++ U32.show(skipped))

def loop(fuel: Nat,+w: Watch,state: Progress) -> IO(String):
  match fuel state:
    case _ Found{body,n}:
      do IO<String>:
        IO.print("Skipped: " ++ U32.show(n))
        return body
    case _ Stopped{n}: stopped(n)
    case 0n Poll{c,_,n}:
      do IO<String>:
        WS.shutdown(c)
        stopped(n)
    case 1n+k Poll{c,queue,n}:
      do IO<String>:
        next : Progress <- poll(w,c,queue,n)
        loop(k,w,next)

def subscribed(+db: U32,pair: WS.Conn & String,topic: String,secret: String,ms: U32,pairing: Bool) -> IO(String):
  (c,doc) = pair
  do IO<String>:
    ok : String <- sql(db,"SELECT coalesce(json_extract(?1,'$.id')=1 AND json_type(?1,'$.result')='text',0)",[doc])
    check(String.eq(ok,"1"),"Relay refused subscription")
    start : U32 <- IO.try(U32,K.wc.millis())
    loop(budget(),Watch{db,topic,secret,pairing,start,ms},Poll{c,[],0})

def receive(+db: U32,relay: Relay,+topic: String,secret: String,ms: U32,pairing: Bool) -> IO(String):
  do IO<String>:
    c : WS.Conn <- dial(db,relay)
    next : WS.Conn <- send(c,rpc("1","irn_subscribe","{\"topic\":" ++ R.quote(topic) ++ "}"))
    pair : WS.Conn & String <- read(next,5000)
    subscribed(db,pair,topic,secret,ms,pairing)
