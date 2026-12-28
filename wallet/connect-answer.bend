import Base
import ./connect-reply.bend as R
import ./connect-plan.bend as P
import ./connect-session.bend as S
import ./connect-call.bend as C
import ./connect-request.bend as Q
import ./connect-relay.bend as L
import ./connect-crypto.bend as K
import ./evm-reserve.bend as Reserve
import ./plan.bend as Plan
import ./store.bend as Store
import ./result.bend as Read
import ./recover-words.bend as Recover
import ../bitcoin/tx.bend as Tx
import ../evm/intent.bend as I
import ../evm/typed-json.bend as J
import ../evm/typed.bend as T
import ../preimage.bend as Pre
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.5/bytes.bend as B
import bend-kit-websocket@0.5.1.0/websocket.bend as WS

type Choice is Data:
  Payment{file: String}
  Vote{file: String}
  Rejection{}
  Resend{}

def hash(data: I.Octets) -> IO(I.Octets):
  do IO<I.Octets>:
    b : B.Bytes <- Q.keccak(Tx.to_bytes(data))
    return Tx.of_bytes(b)

def recover(data: B.Bytes) -> IO(String):
  B.Bytes{n,a} = data
  do IO<String>:
    pub : B.Bytes <- K.output(Recover.recover.words(n,a))
    digest : B.Bytes <- Q.keccak(pub)
    return "0x" ++ String.drop(B.to_hex(digest),24n)

def signature(file: String,doc: T.Document,account: String) -> IO(String):
  do IO<String>:
    +raw : String <- Input.file(file)
    L.check(Nat.is_eq(String.length(raw),132n),"Expected a 65-byte vote signature")
    +sig : I.Octets <- Input.require(I.Octets,J.hex(raw),"Invalid signature")
    +v : Nat <- Input.require(Nat,List.get(&2,Nat,sig,64n),"Missing recovery byte")
    L.check(Nat.is_eq(v,27n) || Nat.is_eq(v,28n),"Expected recovery byte 27 or 28")
    half : I.Octets <- Input.require(I.Octets,D.hex("7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0"),"Invalid curve order")
    L.check(I.ordered(List.take(&2,Nat,List.drop(&2,Nat,sig,32n),32n),half),"Noncanonical vote signature")
    digest : I.Octets <- Pre.digest_parts(~hash,T.signing(doc))
    actual : String <- recover(Tx.to_bytes(Tx.cat(digest,Tx.cat(List.take(&2,Nat,sig,64n),[Nat.sub(v,27n)]))))
    L.check(String.eq(actual,account),"Signature does not match this ballot and account")
    return Q.hex(sig)

def transaction(file: String,r: P.Record,+i: C.Intent) -> IO(String):
  P.Record{session,+topic,+id,profile,_,_,digest,_} = r
  C.Intent{net,sender,_} = i
  do IO<String>:
    +db : U32 <- Read.open(file,"connect")
    +plan : String <- Plan.digest(Json.utf8(topic ++ ":" ++ id),"connect")
    +tables : String <- Store.scalar(db,"SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'",[])
    L.check(Plan.has(tables,"connect_plans"),"No saved application payment")
    _ : String <- Store.scalar(db,"SELECT e.id FROM connect_plans c JOIN evm_plans e ON e.id=c.plan WHERE c.plan=? AND c.topic=? AND c.session=? AND c.request=? AND c.digest=? AND e.raw=c.raw AND e.name=? AND e.sender=? AND e.chain_id=? AND e.kind='original'",[plan,topic,session,id,digest,profile,sender,Reserve.chain(net)])
    L.check(Plan.has(tables,"evm_attempts"),"Payment not submitted")
    attempts : String <- Store.scalar(db,"SELECT CAST(count(*) AS TEXT) FROM evm_attempts a JOIN evm_plans e ON e.id=a.plan WHERE e.original=?",[plan])
    L.check(Bool.not(String.eq(attempts,"0")),"Payment not submitted")
    # A freshly submitted speed-up can leave the old plan marked pending until evm-status.
    +winner : String <- Store.scalar(db,"WITH candidates AS (SELECT e.id,e.rowid AS seq,e.state,CASE WHEN e.state GLOB 'confirmed at *' OR e.state GLOB 'failed at *' THEN 3 " ++
      "WHEN e.state='submitted' THEN 2 WHEN e.state='pending' THEN 1 ELSE 0 END AS rank FROM evm_plans e JOIN evm_attempts a ON a.plan=e.id " ++
      "JOIN evm_plans root ON root.id=e.original AND root.sender=e.sender AND root.chain_id=e.chain_id AND root.nonce=e.nonce AND root.name=e.name WHERE root.id=?) " ++
      "SELECT CASE WHEN count(*)=1 THEN min(id) ELSE '' END FROM candidates c WHERE rank>0 AND rank=(SELECT max(rank) FROM candidates) " ++
      "AND (rank=3 OR NOT EXISTS(SELECT 1 FROM candidates WHERE seq>c.seq AND state='prepared'))",[plan])
    L.check(Bool.not(String.is_empty(winner)),"Submission unknown. Check evm-status before answering")
    +kind : String <- Store.scalar(db,"SELECT kind FROM evm_plans WHERE id=?",[winner])
    L.check(String.eq(kind,"original") || String.eq(kind,"speed-up"),"The replacement is not this payment")
    raw : String <- Store.scalar(db,"SELECT raw FROM evm_plans WHERE id=?",[winner])
    P.verify(i,raw)
    +txid : String <- Store.scalar(db,"SELECT txid FROM evm_attempts WHERE plan=?",[winner])
    signed : String <- Store.scalar(db,"SELECT signed FROM evm_attempts WHERE plan=?",[winner])
    bytes : I.Octets <- Input.require(I.Octets,J.hex(signed),"Invalid saved transaction")
    actual : I.Octets <- hash(bytes)
    L.check(String.eq(Q.hex(actual),txid),"Wrong saved transaction hash")
    Store.finish(db)
    return txid

def result(+r: P.Record,c: Choice,account: String) -> IO(String):
  match r c:
    case P.Record{_,_,_,_,_,_,_,Q.Send{i}} Payment{file}: transaction(file,r,i)
    case P.Record{_,_,_,_,_,_,_,Q.Ballot{_,_,_,doc}} Vote{file}: signature(file,doc,account)
    case _ _: IO.die(String,1,"Wrong request type")

def body(+r: P.Record,+c: Choice,account: String,id: String) -> IO(String):
  match c:
    case Rejection{}: IO.pure(String,"{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"error\":{\"code\":5000,\"message\":\"User rejected\"}}")
    case _:
      do IO<String>:
        value : String <- result(r,c,account)
        return "{\"jsonrpc\":\"2.0\",\"id\":" ++ id ++ ",\"result\":\"" ++ value ++ "\"}"

def refusal(c: Choice) -> Bool:
  match c:
    case Rejection{}: True{}
    case _: False{}

def fix(+db: U32,+r: P.Record,+c: Choice,+key: String,account: String,+prior: String) -> IO(Unit):
  P.Record{_,+topic,+id,_,_,review,digest,_} = r
  do IO<Unit>:
    +doc : String <- body(r,c,account,id)
    Bool.pick(Unit -> IO(Unit),String.is_empty(prior),_ => do IO<Unit>:
      message : String <- K.seal(key,doc)
      L.exec(db,"INSERT INTO answers(topic,id,digest,message,refusal) VALUES(?,?,?,?,?)",[topic,id,digest,message,Bool.pick(String,refusal(c),"1","0")]),_ => do IO<Unit>:
      saved : String <- K.open(key,prior)
      L.check(String.eq(saved,doc),"A different answer is already saved"))(Unit{})
    IO.print(review ++ "\nReply: " ++ doc)

def save(db: U32,c: Choice,r: P.Record,key: String,account: String,prior: String) -> IO(Unit):
  match c:
    case Resend{}: L.check(Bool.not(String.is_empty(prior)),"No saved answer")
    case other: fix(db,r,other,key,account,prior)

def publish(+db: U32,c: WS.Conn,id: String,expiry: U32,out: R.Output) -> IO(Unit):
  match out:
    case R.Quiet{}: IO.die(Unit,1,"Request closed or expired")
    case R.Publish{+topic,message}:
      do IO<Unit>:
        last : WS.Conn <- L.encrypted(db,c,topic,message,"1109",expiry)
        L.exec(db,"UPDATE answers SET confirmed=1 WHERE topic=? AND id=?",[topic,id])
        L.exec(db,"COMMIT",[])
        WS.shutdown(last)
        IO.print("Relay confirmed publication")

def send(+db: U32,c: WS.Conn,r: P.Record) -> IO(Unit):
  P.Record{+session,+topic,+id,_,_,_,+digest,_} = r
  do IO<Unit>:
    L.exec(db,"BEGIN IMMEDIATE",[])
    +current : String <- L.sql(db,"SELECT topic FROM sessions WHERE id=?",[session])
    status : String <- L.sql(db,"SELECT status FROM sessions WHERE id=?",[session])
    end : String <- L.sql(db,"SELECT expiry FROM sessions WHERE id=?",[session])
    +x : U32 <- L.decimal(end)
    expiry : String <- L.sql(db,"SELECT json_extract(doc,'$.params.request.expiryTimestamp') FROM requests WHERE session=? AND id=? AND digest=?",[session,id,digest])
    +u : U32 <- L.decimal(expiry)
    doc : String <- L.sql(db,"SELECT doc FROM requests WHERE session=? AND id=?",[session,id])
    +rpc : String <- S.rpc_id(db,doc)
    +msg : String <- L.sql(db,"SELECT message FROM answers WHERE topic=? AND id=? AND digest=?",[topic,id,digest])
    done : String <- L.sql(db,"SELECT confirmed FROM answers WHERE topic=? AND id=?",[topic,id])
    no : String <- L.sql(db,"SELECT refusal FROM answers WHERE topic=? AND id=?",[topic,id])
    admitted : R.State = R.step(current,rpc,x,u,R.Absent{},R.ReplyEvent{topic,id,R.Admit{}})
    action : R.Action = Bool.pick(R.Action,String.eq(no,"1"),R.Refuse{msg},R.Answer{msg})
    saved : R.State = R.step(current,rpc,x,u,admitted,R.ReplyEvent{topic,id,action})
    event : R.Action = Bool.pick(R.Action,String.eq(status,"active"),R.Attempt{String.eq(done,"1")},R.Revoke{})
    state : R.State = R.step(current,rpc,x,u,saved,R.ReplyEvent{current,rpc,event})
    now : U32 <- L.now(db)
    publish(db,c,id,Bool.pick(U32,U32.is_lt(u,x),u,x),R.wire(current,state,x,u,now))

def choose(+db: U32,relay: L.Relay,c: Choice,+r: P.Record) -> IO(Unit):
  P.Record{+session,+topic,+id,_,origin,review,digest,_} = r
  do IO<Unit>:
    _ : String <- L.sql(db,"SELECT id FROM requests WHERE session=? AND id=? AND digest=? AND origin=? AND review=?",[session,id,digest,origin,review])
    +key : String <- L.sql(db,"SELECT secret FROM sessions WHERE id=?",[session])
    derived : String <- K.topic(key)
    L.check(String.eq(derived,topic),"Session key mismatch")
    account : String <- L.sql(db,"SELECT account FROM sessions WHERE id=?",[session])
    prior : String <- L.sql(db,"SELECT coalesce((SELECT message FROM answers WHERE topic=?1 AND id=?2),'') WHERE NOT EXISTS(SELECT 1 FROM answers WHERE topic=?1 AND id=?2 AND confirmed=1)",[topic,id])
    save(db,c,r,key,account,prior)
    L.exec(db,"COMMIT",[])
    IO.print_err("Answer saved. Delivery is unknown until the relay confirms publication. Use resend to retry.")
    conn : WS.Conn <- L.dial(db,relay)
    send(db,conn,r)

def run(+db: U32,relay: L.Relay,+session: String,+id: String,c: Choice) -> IO(Unit):
  do IO<Unit>:
    L.exec(db,"BEGIN IMMEDIATE",[])
    doc : String <- L.sql(db,"SELECT doc FROM requests WHERE session=? AND id=? AND json_extract(doc,'$.params.request.expiryTimestamp')>unixepoch()",[session,id])
    r : P.Record <- P.record(db,session,id,doc)
    choose(db,relay,c,r)
