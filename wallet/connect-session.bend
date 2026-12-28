import Base
import ./connect.bend as C
import ./connect-relay.bend as L
import ./connect-crypto.bend as K
import ./result.bend as R
import ../evm/intent.bend as E
import bend-kit-websocket@0.5.1.0/websocket.bend as WS
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def store(+path: String) -> IO(U32):
  do IO<U32>:
    _ : U32 <- IO.try(U32,K.wc.guard(path))
    +db : U32 <- IO.try(U32,SQL.db.open(path))
    L.exec(db,"PRAGMA application_id=1398227761",[])
    L.exec(db,"PRAGMA secure_delete=ON",[])
    L.exec(db,"CREATE TABLE IF NOT EXISTS identity(seed TEXT NOT NULL)",[])
    seed : String <- K.random()
    L.exec(db,"INSERT INTO identity SELECT ? WHERE NOT EXISTS(SELECT 1 FROM identity)",[seed])
    L.exec(db,"CREATE TABLE IF NOT EXISTS sessions(id INTEGER PRIMARY KEY,pair TEXT UNIQUE,topic TEXT UNIQUE,secret TEXT,doc TEXT,expiry INTEGER,status TEXT,profile TEXT,chain TEXT,account TEXT,methods TEXT)",[])
    L.exec(db,"CREATE TABLE IF NOT EXISTS seen(session INTEGER,id TEXT,PRIMARY KEY(session,id))",[])
    L.exec(db,"CREATE TABLE IF NOT EXISTS requests(session INTEGER,id TEXT,origin TEXT,doc TEXT,review TEXT,digest TEXT,PRIMARY KEY(session,id))",[])
    L.exec(db,"CREATE TABLE IF NOT EXISTS answers(topic TEXT,id TEXT,digest TEXT,message TEXT,refusal INTEGER,confirmed INTEGER DEFAULT 0,PRIMARY KEY(topic,id))",[])
    L.exec(db,"UPDATE sessions SET status='expired',secret=NULL WHERE expiry<=unixepoch() AND status IN ('active','pending')",[])
    return db

def list(db: U32) -> IO(Unit):
  do IO<Unit>:
    text : String <- L.sql(db,"SELECT coalesce(group_concat(id||' '||status||' '||coalesce(profile||' '||chain||' '||account||' '||methods,'')||' expires '||expiry,char(10)),'No sessions') FROM sessions",[])
    IO.print(text)

def field(+key: String,xs: C.Names) -> String:
  match xs:
    case []: ""
    case +h <> t: Bool.pick(String,String.starts_with(h,key),String.drop(h,String.length(key)),field(key,t))

def safe(s: String) -> String:
  match s:
    case SNil{}: ""
    case SCon{Chr{+c},t}: SCon{Chr{Bool.pick(U32,U32.is_le(32,c) && U32.is_lt(c,127),c,63)},safe(t)}

def show(+db: U32,+id: String,+doc: String) -> IO(Unit):
  do IO<Unit>:
    meta : String <- L.sql(db,"SELECT json_object('name',substr(json_extract(?1,'$.params.proposer.metadata.name'),1,80),'url',substr(json_extract(?1,'$.params.proposer.metadata.url'),1,160),'icon',substr(json_extract(?1,'$.params.proposer.metadata.icons[0]'),1,160))",[doc])
    required : String <- L.get(db,doc,"params.requiredNamespaces")
    optional : String <- L.get(db,doc,"params.optionalNamespaces")
    IO.print("Proposal " ++ id ++ " (unverified) " ++ safe(meta) ++ "\nRequired: " ++ safe(required) ++ "\nOptional: " ++ safe(optional))

def rpc_id(db: U32,doc: String) -> IO(String):
  L.sql(db,"SELECT CAST(json_extract(?1,'$.id') AS TEXT) WHERE json_extract(?1,'$.jsonrpc')='2.0' AND json_type(?1,'$.id')='integer' AND " ++
      "json_extract(?1,'$.id') BETWEEN 0 AND 9007199254740991 AND json_type(?1,'$.params')='object' AND json_type(?1,'$.error') IS NULL AND " ++
      "json_type(?1,'$.result') IS NULL",[doc])

def proposal(+db: U32,+topic: String,secret: String,+limit: U32,+doc: String) -> IO(Unit):
  do IO<Unit>:
    _ : String <- rpc_id(db,doc)
    expiry : String <- L.sql(db,"SELECT json_extract(?1,'$.params.expiryTimestamp') WHERE json_extract(?1,'$.method')='wc_sessionPropose' AND " ++
      "json_type(?1,'$.params.expiryTimestamp')='integer' AND json_type(?1,'$.params.requiredNamespaces')='object' AND " ++
      "coalesce(json_type(?1,'$.params.optionalNamespaces'),'object')='object' AND json_type(?1,'$.params.requests') IS NULL AND " ++
      "coalesce(json_extract(?1,'$.params.pairingTopic'),?2)=?2 AND json_type(?1,'$.params.relays')='array' AND EXISTS(SELECT 1 FROM " ++
      "json_each(?1,'$.params.relays') WHERE json_extract(value,'$.protocol')='irn') AND json_type(?1,'$.params.proposer.metadata')='object' " ++
      "AND json_type(?1,'$.params.proposer.publicKey')='text' AND length(json_extract(?1,'$.params.proposer.publicKey'))=64",[doc,topic])
    pub : String <- L.get(db,doc,"params.proposer.publicKey")
    seed : String <- K.random()
    _ : String <- K.key(1,seed,pub)
    +end : U32 <- L.decimal(expiry)
    +until : U32 = Bool.pick(U32,U32.is_lt(end,limit),end,limit)
    t : U32 <- L.now(db)
    L.check(U32.is_lt(t,until),"Expired proposal")
    id : String <- R.scalar(db,"connect","INSERT INTO sessions(pair,topic,secret,doc,expiry,status) VALUES(?1,?1,?2,?3,?4,'pending') RETURNING CAST(id AS TEXT)",[topic,secret,doc,U32.show(until)])
    show(db,id,doc)

def pair_uri(+db: U32,relay: L.Relay,parts: C.Names) -> IO(Unit):
  match parts:
    case [+prefix,query]:
      do IO<Unit>:
        +topic : String = String.take(String.drop(prefix,3n),64n)
        +args : C.Names = String.split(query,'&')
        +key : String = field("symKey=",args)
        +t : U32 <- L.now(db)
        +exp : String = field("expiryTimestamp=",args)
        +limit : U32 <- L.decimal(Bool.pick(String,String.is_empty(exp),U32.show(U32.add(t,300)),exp))
        L.check(String.eq(prefix,"wc:" ++ topic ++ "@2") && Nat.is_eq(String.length(key),64n) && String.eq(field("relay-protocol=",args),"irn") && Nat.is_eq(List.length(&2,String,args),Bool.pick(Nat,String.is_empty(exp),2n,3n)) && U32.is_lt(t,limit),"Invalid or expired pairing URI")
        digest : String <- K.topic(key)
        L.check(String.eq(digest,topic),"Pairing topic mismatch")
        doc : String <- L.receive(db,relay,topic,key,10000,True{})
        proposal(db,topic,key,limit,doc)
    case _: IO.die(Unit,1,"Invalid pairing URI")

def pair(db: U32,relay: L.Relay) -> IO(Unit):
  do IO<Unit>:
    uri : String <- IO.try(String,K.wc.uri())
    pair_uri(db,relay,String.split(uri,'?'))

def methods(+s: String) -> IO(C.Methods):
  +send = String.eq(s,"eth_sendTransaction")
  +typed = String.eq(s,"eth_signTypedData_v4")
  both = String.eq(s,"eth_sendTransaction,eth_signTypedData_v4") || String.eq(s,"eth_signTypedData_v4,eth_sendTransaction")
  do IO<C.Methods>:
    L.check(send || typed || both,"Choose supported methods explicitly")
    return Bool.pick(C.Methods,send,C.Send{},Bool.pick(C.Methods,typed,C.Typed{},C.Both{}))

def chain_id(parts: C.Names) -> IO(String):
  match parts:
    case [_,id]: IO.pure(String,"eip155:" ++ id)
    case _: IO.die(String,1,"Invalid EVM network")

def network(net: Maybe<&2,E.Network>) -> IO(String):
  match net:
    case Some{n}: chain_id(String.split(E.spending(n),':'))
    case None{}: IO.die(String,1,"Expected an EVM profile")

def grant(file: String,+profile: String,choice: String,expiry: U32) -> IO(C.Grant):
  do IO<C.Grant>:
    L.check(R.public(profile,32n),"Invalid profile")
    m : C.Methods <- methods(choice)
    +db : U32 <- IO.try(U32,SQL.db.open(file))
    L.exec(db,"PRAGMA query_only=ON",[])
    L.exec(db,"BEGIN",[])
    name : String <- L.sql(db,"SELECT chain||':'||network FROM profiles WHERE name=?",[profile])
    chain : String <- network(E.lookup(name))
    account : String <- L.sql(db,"SELECT lower(address) FROM profiles WHERE name=? AND length(address)=42 AND substr(address,1,2)='0x' AND substr(address,3) NOT GLOB '*[^0-9a-fA-F]*'",[profile])
    IO.try(Unit,SQL.db.close(db))
    return C.Grant{chain,account,m,expiry}

def quotes(names: C.Names) -> C.Names:
  match names:
    case []: []
    case h <> t: R.quote(h) <> quotes(t)

def array(names: C.Names) -> String:
  "[" ++ String.join(quotes(names),",") ++ "]"

def encode(ns: C.Namespace) -> String:
  C.Namespace{chains,accounts,ms,events} = ns
  "{\"eip155\":{\"chains\":" ++ array(chains) ++ ",\"accounts\":" ++ array(accounts) ++ ",\"methods\":" ++ array(ms) ++ ",\"events\":" ++ array(events) ++ "}}"

# Methods offered on a different chain cannot be combined with the selected chain.
def coverage(db: U32,doc: String,g: C.Grant) -> IO(String):
  C.Grant{chain,_,m,_} = g
  L.sql(db,"WITH ns AS (SELECT 1 req,key,value FROM json_each(?1,'$.params.requiredNamespaces') UNION ALL " ++
    "SELECT 0,key,value FROM json_each(?1,'$.params.optionalNamespaces')), " ++
    "applicable AS (SELECT * FROM ns WHERE key IN ('eip155',?2) AND " ++
    "((key=?2 AND json_type(value,'$.chains') IS NULL) OR (json_type(value,'$.chains')='array' AND " ++
    "EXISTS(SELECT 1 FROM json_each(ns.value,'$.chains') WHERE value=?2)))) " ++
    "SELECT CASE WHEN EXISTS(SELECT 1 FROM ns WHERE req AND key NOT IN ('eip155',?2) " ++
    "AND key NOT LIKE 'eip155:%') THEN 5104 " ++
    "WHEN EXISTS(SELECT 1 FROM ns WHERE req AND (key NOT IN ('eip155',?2) OR " ++
    "(key='eip155' AND json_type(value,'$.chains') IS NOT 'array') OR " ++
    "(json_type(value,'$.chains') IS NOT NULL AND (json_array_length(value,'$.chains') IS NOT 1 " ++
    "OR json_extract(value,'$.chains[0]') IS NOT ?2)))) THEN 5100 " ++
    "WHEN EXISTS(SELECT 1 FROM ns WHERE req AND (json_type(value,'$.events') IS NOT 'array' OR " ++
    "json_array_length(value,'$.events')<>0)) THEN 5102 " ++
    "WHEN EXISTS(SELECT 1 FROM ns WHERE req AND EXISTS(SELECT 1 FROM json_each(ns.value) " ++
    "WHERE key NOT IN ('chains','methods','events'))) THEN 5104 " ++
    "WHEN EXISTS(SELECT 1 FROM ns WHERE req AND (json_type(value,'$.methods') IS NOT 'array' OR " ++
    "EXISTS(SELECT 1 FROM json_each(ns.value,'$.methods') WHERE type<>'text' OR value NOT IN " ++
    "(SELECT value FROM json_each(?3))))) OR EXISTS(SELECT 1 FROM json_each(?3) choice WHERE NOT EXISTS " ++
    "(SELECT 1 FROM applicable a,json_each(a.value,'$.methods') method WHERE json_type(a.value,'$.methods')='array' " ++
    "AND method.value=choice.value)) THEN 5101 ELSE 0 END",[doc,chain,array(C.methods(m))])

type Pending is Data:
  Pending{id: String,topic: String,secret: String,doc: String,rpc: String,expiry: U32}

def pending(+db: U32,+id: String) -> IO(Pending):
  do IO<Pending>:
    topic : String <- L.sql(db,"SELECT pair FROM sessions WHERE id=? AND status='pending' AND expiry>unixepoch()",[id])
    secret : String <- L.sql(db,"SELECT secret FROM sessions WHERE id=?",[id])
    +doc : String <- L.sql(db,"SELECT doc FROM sessions WHERE id=?",[id])
    rpc : String <- rpc_id(db,doc)
    expiry : String <- L.sql(db,"SELECT expiry FROM sessions WHERE id=?",[id])
    t : U32 <- L.decimal(expiry)
    return Pending{id,topic,secret,doc,rpc,t}

def reject(+db: U32,relay: L.Relay,p: Pending,reason: String) -> IO(Unit):
  Pending{id,topic,secret,_,rpc,expiry} = p
  do IO<Unit>:
    L.exec(db,"UPDATE sessions SET status='rejected',secret=NULL WHERE id=?",[id])
    c : WS.Conn <- L.dial(db,relay)
    next : WS.Conn <- L.publish(db,c,topic,secret,"{\"jsonrpc\":\"2.0\",\"id\":" ++ rpc ++ ",\"error\":" ++ reason ++ "}","1120",expiry)
    WS.shutdown(next)
    IO.print("Proposal rejected")

def settle(+db: U32,relay: L.Relay,p: Pending,+profile: String,+g: C.Grant) -> IO(Unit):
  Pending{+id,pair,secret,doc,rpc,+limit} = p
  C.Grant{chain,account,m,+expiry} = g
  do IO<Unit>:
    peer : String <- L.get(db,doc,"params.proposer.publicKey")
    +seed : String <- K.random()
    +pub : String <- K.key(0,seed,"")
    +key : String <- K.shared(seed,peer)
    +topic : String <- K.topic(key)
    response : String = "{\"jsonrpc\":\"2.0\",\"id\":" ++ rpc ++ ",\"result\":{\"relay\":{\"protocol\":\"irn\"},\"responderPublicKey\":" ++ R.quote(pub) ++ "}}"
    params : String = "{\"relay\":{\"protocol\":\"irn\"},\"controller\":{\"publicKey\":" ++ R.quote(pub) ++ ",\"metadata\":{\"name\":\"Sigmoid\",\"description\":\"Wallet\",\"url\":\"https://github.com/paymog/sigmoid-wallet\",\"icons\":[]}},\"expiry\":" ++ U32.show(expiry) ++ ",\"namespaces\":" ++ encode(C.namespace(g)) ++ "}"
    c : WS.Conn <- L.dial(db,relay)
    t : U32 <- L.now(db)
    +deadline : U32 = Bool.pick(U32,U32.is_lt(limit,expiry),limit,expiry)
    L.check(U32.is_lt(t,deadline),"Expired")
    L.exec(db,"UPDATE sessions SET topic=?,secret=?,status='active',profile=?,chain=?,account=?,methods=?,expiry=? WHERE id=?",[topic,key,profile,chain,account,String.join(C.methods(m),","),U32.show(expiry),id])
    next : WS.Conn <- L.publish(db,c,pair,secret,response,"1101",deadline)
    last : WS.Conn <- L.publish(db,next,topic,key,L.rpc("2","wc_sessionSettle",params),"1102",deadline)
    WS.shutdown(last)
    IO.print("Approved session " ++ id ++ " for " ++ profile ++ " until " ++ U32.show(expiry))

def approve(+db: U32,+relay: L.Relay,+p: Pending,file: String,+profile: String,choice: String,+until: String) -> IO(Unit):
  Pending{_,_,_,doc,_,_} = p
  do IO<Unit>:
    +now : U32 <- L.now(db)
    +expiry : U32 <- L.decimal(Bool.pick(String,String.is_empty(until),U32.show(U32.add(now,86400)),until))
    L.check(U32.is_lt(now,expiry) && U32.is_le(expiry,U32.add(now,604800)),"Expiry must be within seven days")
    +g : C.Grant <- grant(file,profile,choice,expiry)
    +code : String <- coverage(db,doc,g)
    Bool.pick(Unit -> IO(Unit),String.eq(code,"0"),_ => settle(db,relay,p,profile,g),
      _ => reject(db,relay,p,"{\"code\":" ++ code ++ ",\"message\":\"Unsupported permissions\"}"))(Unit{})
