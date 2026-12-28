import Base
import ./approval.bend as A
import ./sol-retry.bend as Retry
import ./sol-nonce.bend as Nonce
import ../sol/nonce.bend as N
import ../amount-word.bend as Amount
import ./spl-pay.bend as Spl
import ./rpc.bend as Rpc
import ./core.bend as Core
import ./store.bend as Store
import ./watch.bend as W
import ./sol-sync.bend as S
import ./sol-pay.bend as Pay
import ../sol/returned.bend as R
import ../sol/address.bend as Sol
import ../decoding.bend as D
import ../input.bend as Input
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-int@0.2.0.0/int.bend as Int

def verify.words(n: U32, data: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32>):
  import "./verify.c"
  import "./verify.js"

def verify(mode: A.Mode, bytes: Bytes.Bytes) -> IO(Unit):
  Bytes.Bytes{n, a} = bytes
  do IO<Unit>:
    _ : U32 <- A.checked(U32, mode, verify.words(n, a))
    return Unit{}

def validate(+mode: A.Mode, +db: U32, +id: String, +text: String) -> IO(String):
  do IO<String>:
    A.check(mode, Nat.is_le(String.length(text), 1644n), "Oversize Solana transaction")
    +raw : D.Octets <- A.require(D.Octets, mode, D.base64(text), "Invalid signed base64")
    payer : String <- Store.scalar(db, "SELECT payer FROM sol_plans WHERE id=?", [id])
    key : D.Octets <- S.fixed(payer, 32n)
    +stored : String <- Store.scalar(db, "SELECT message FROM sol_plans WHERE id=?", [id])
    +msg : String = String.drop(stored,Bool.pick(Nat,String.starts_with(stored,"nonce:"),6n,0n))
    saved : D.Octets <- A.require(D.Octets, mode, D.base64(String.drop(msg, Bool.pick(Nat, String.starts_with(msg, "spl:"), 4n, 0n))), "Invalid saved message")
    +body : D.Octets = List.drop(&2, Nat, raw, 1n)
    +sig : D.Octets = List.take(&2, Nat, body, 64n)
    A.check(mode, Nat.is_eq(List.length(&2, Nat, sig), 64n) && R.matches(saved, sig, raw), "Modified Solana message")
    verify(mode, Tx.to_bytes(List.append(&2, Nat, key, body)))
    return Sol.encode(sig)

def record(+db: U32, +id: String, +signature: String, +text: String) -> IO(String):
  do IO<String>:
    Store.execute(db, "INSERT OR IGNORE INTO sol_attempts(plan,signature,raw) VALUES(?,?,?)", [id, signature, text])
    Store.scalar(db, "SELECT signature FROM sol_attempts WHERE plan=? AND signature=? AND raw=?", [id, signature, text])

def attempt(checked: Maybe<&1, String & String>, submit: Bool, +db: U32, +id: String) -> IO(String):
  match checked submit:
    case Some{(hash, raw)} _:
      record(db, id, hash, raw)
    case None{} False{}:
      Store.scalar(db, "SELECT signature FROM sol_attempts WHERE plan=?", [id])
    case None{} True{}:
      do IO<String>:
        +text : String <- Input.stdin()
        signature : String <- validate(A.Human{}, db, id, text)
        record(db, id, signature, text)

def send(node: Core.Node, signature: String, raw: String) -> IO(String):
  do IO<String>:
    options : Json.Val = Json.Obj{[(Json.utf8("encoding"), W.string("base64")), (Json.utf8("skipPreflight"), Json.Flag{False{}}), (Json.utf8("preflightCommitment"), W.string("finalized"))]}
    result : Json.Val <- Rpc.get(node, "sendTransaction", [W.string(raw), options])
    Input.check(Core.equals(result, signature), "Unexpected Solana signature")
    return "submitted"

def dispatch(decision: Retry.Decision, +db: U32, +id: String, +node: Core.Node, +signature: String) -> IO(String):
  match decision:
    case Retry.Report{status}:
      IO.pure(String, status)
    case Retry.CheckHash{}:
      do IO<String>:
        hash : String <- Store.scalar(db, "SELECT hash FROM sol_plans WHERE id=?", [id])
        valid : Bool <- Pay.valid_hash(node, hash)
        text : String <- Store.scalar(db, "SELECT raw FROM sol_attempts WHERE plan=? AND signature=?", [id, signature])
        bytes : D.Octets <- Input.require(D.Octets, D.base64(text), "Invalid saved transaction")
        packet : D.Octets <- Input.require(D.Octets, Retry.release(valid, bytes), "Invalid Solana blockhash")
        +raw : String = D.base64_encode(packet)
        +msg : String <- Store.scalar(db, "SELECT message FROM sol_plans WHERE id=?", [id])
        Spl.recheck(String.starts_with(msg, "spl:"), db, node, msg, raw)
        send(node,signature,raw)

def reconcile(missing: Bool, state: String, submit: Bool, +db: U32, +id: String, +node: Core.Node, signature: String) -> IO(String):
  match missing:
    case False{}:
      dispatch(Retry.decide(False{}, submit, False{}, state), db, id, node, signature)
    case True{}:
      do IO<String>:
        +expiry : String <- Store.scalar(db, "SELECT expiry FROM sol_plans WHERE id=?", [id])
        height : Json.Val <- Rpc.get(node, "getBlockHeight", [S.finalized()])
        now : Int.U64 <- S.amount(Rpc.json(height))
        last : Int.U64 <- S.amount(expiry)
        dispatch(Retry.decide(True{}, submit, Retry.current(now, last), state), db, id, node, signature)

def history(db: U32, node: Core.Node, signature: String) -> IO(String):
  do IO<String>:
    result : Json.Val <- Rpc.get(node, "getSignatureStatuses", [Json.Arr{[W.string(signature)]}, Json.Obj{[(Json.utf8("searchTransactionHistory"), Json.Flag{True{}})]}])
    Store.scalar(db, "SELECT CASE WHEN s='null' THEN 'missing' WHEN json_type(s,'$.err')='null' THEN s->>'confirmationStatus' WHEN s->>'confirmationStatus'='finalized' THEN 'failed' ELSE 'failure-pending' END FROM (SELECT ?1->'$.value[0]' AS s) WHERE json_array_length(?1,'$.value')=1 AND (s='null' OR (s->>'confirmationStatus' IN ('processed','confirmed','finalized') AND json_type(s,'$.err') IN ('object','text','null')))", [Rpc.json(result)])

def report(+state: String) -> String:
  Bool.pick(String,String.eq(state,"failure-pending"),"failed",state)

type Observation is Data:
  Observed{account: String, authority: String, value: String, fee: String, slot: String}

def observation(decoded: Maybe<&2, N.Account>, account: String, slot: String) -> Observation:
  match decoded:
    case None{}: Observed{"","","","",slot}
    case Some{N.Account{authority,value,fee}}: Observed{account,Sol.encode(authority),Sol.encode(value),Int.U64.show(Amount.le64(fee)),slot}

def observe(pair: String & String & Maybe<&2, N.Account>, db: U32, account: String) -> IO(Observation):
  (slot,(a,decoded)) = pair
  do IO<Observation>:
    owner : String <- Store.scalar(db,"SELECT coalesce(?1->>'owner','')",[a])
    return observation(Bool.pick(Maybe<&2,N.Account>,String.eq(owner,"11111111111111111111111111111111"),decoded,None{}),account,slot)

def apply(action: Retry.Action, seen: Observation, +db: U32, +id: String, +node: Core.Node, signature: String) -> IO(String):
  match action:
    case Retry.Keep{state}: IO.pure(String,state)
    case Retry.Stop{+state}:
      Observed{account,authority,value,fee,slot} = seen
      do IO<String>:
        network : String <- Store.scalar(db,"SELECT network FROM sol_plans WHERE id=?",[id])
        Nonce.update(db,network,account,authority,slot,value,fee)
        Store.execute(db,"DELETE FROM sol_nonce_reservations WHERE plan=?",[id])
        return state
    case Retry.Send{bytes}:
      +raw = D.base64_encode(bytes)
      do IO<String>:
        +msg : String <- Store.scalar(db,"SELECT message FROM sol_plans WHERE id=?",[id])
        Spl.durable_recheck(String.starts_with(msg,"nonce:spl:"),db,node,msg,raw)
        send(node,signature,raw)

def decide(+seen: Observation, +account: String, +db: U32, +id: String, node: Core.Node, signature: String, submit: Bool, +state: String) -> IO(String):
  Observed{observed,authority,nonce,_,at} = seen
  do IO<String>:
    +payer : String <- Store.scalar(db,"SELECT payer FROM sol_plans WHERE id=?",[id])
    value : String <- Store.scalar(db,"SELECT hash FROM sol_plans WHERE id=?",[id])
    saved : String <- Store.scalar(db,"SELECT n.slot FROM sol_nonces n JOIN sol_plans p ON p.network=n.network AND p.nonce_account=n.account WHERE p.id=?",[id])
    newest : Int.U64 <- S.amount(saved)
    slot : Int.U64 <- S.amount(at)
    held : String <- Store.scalar(db,"SELECT CAST(EXISTS(SELECT 1 FROM sol_nonce_reservations r JOIN sol_plans p ON p.id=r.plan AND p.network=r.network AND p.nonce_account=r.account AND p.hash=r.nonce WHERE p.id=?) AS TEXT)",[id])
    text : String <- Store.scalar(db,"SELECT raw FROM sol_attempts WHERE plan=?",[id])
    bytes : D.Octets <- Input.require(D.Octets,D.base64(text),"Invalid saved transaction")
    found : Maybe<&2,String> = Bool.pick(Maybe<&2,String>,String.eq(state,"missing"),None{},Some{report(state)})
    final : Bool = String.eq(state,"finalized") || String.eq(state,"failed")
    action : Retry.Action = Retry.durable(account,payer,value,observed,authority,nonce,newest,slot,String.eq(held,"1"),submit,found,final,bytes)
    apply(action,seen,db,id,node,signature)

def check(+account: String, +db: U32, +id: String, +node: Core.Node, +signature: String, submit: Bool) -> IO(String):
  match account:
    case SNil{}:
      do IO<String>:
        +state : String <- history(db,node,signature)
        reconcile(String.eq(state,"missing"),report(state),submit,db,id,node,signature)
    case SCon{_,_}:
      do IO<String>:
        pair : String & String & Maybe<&2,N.Account> <- Nonce.snapshot(db,node,account)
        seen : Observation <- observe(pair,db,account)
        state : String <- history(db,node,signature)
        decide(seen,account,db,id,node,signature,submit,state)

def process(mode: A.Mode, checked: Maybe<&1, String & String>, +submit: Bool, +db: U32, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    network : String <- Store.scalar(db, "SELECT network FROM sol_plans WHERE id=?", [id])
    +node : Core.Node <- S.connect(network, port)
    Nonce.attempts(db)
    Store.add_column(db,"sol_plans","nonce_account","TEXT")
    +signature : String <- attempt(checked, submit, db, id)
    Store.execute(db, "UPDATE sol_attempts SET state=NULL WHERE plan=? AND ?='yes' AND EXISTS(SELECT 1 FROM sol_plans WHERE id=plan AND coalesce(nonce_account,'')='')", [id, Bool.pick(String, submit, "yes", "no")])
    Store.finish(db)
    +write : U32 <- Store.open(file)
    account : String <- Store.scalar(write,"SELECT coalesce(nonce_account,'') FROM sol_plans WHERE id=? AND (substr(message,1,6)='nonce:')=(coalesce(nonce_account,'')<>'')",[id])
    +status : String <- check(account,write,id,node,signature,submit)
    Store.execute(write, "UPDATE sol_attempts SET state=? WHERE plan=?", [status, id])
    Store.payment_check(submit, write, "sol_plans", "id=?", id)
    Store.finish(write)
    note : String = Bool.pick(String,String.eq(status,"nonce-unavailable"),". This transaction can no longer execute. History may be missing. Check balances or another node before paying again.",Bool.pick(String,String.eq(status,"nonce-blocked"),". The nonce account is missing, invalid or no longer controlled by the payer. The reservation remains. Check the account and signature history.",Bool.pick(String,String.eq(status,"nonce-stale"),". The node is behind the saved nonce slot. Check again with a current node.","")))
    A.done(mode, signature, status, signature ++ " " ++ status ++ note)
def run(submit: Bool, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.plan(file, id, "sol_plans")
    process(A.Human{}, None{}, submit, db, file, id, port)
