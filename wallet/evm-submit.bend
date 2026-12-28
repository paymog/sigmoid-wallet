import Base
import ./approval.bend as A
import ./token-pay.bend as Token
import ./evm-speed-up.bend as Speed
import ./evm-speed.bend as S
import ./swap-receipt.bend as Settlement
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./rpc.bend as Rpc
import ./core.bend as Core
import ./watch.bend as W
import ./store.bend as Store
import ./recover.bend as Recover
import ../evm/intent.bend as I
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json

import ./evm-retry.bend as R
import ./evm-outcome.bend as O
import ./evm-observe.bend as Observe
import ./evm-reserve.bend as Reserve
import ./base-oracle.bend as Oracle
import ./base-settlement.bend as Rollup

def validate(+mode: A.Mode, +db: U32, +id: String, sender: String, +signed: String) -> IO(String):
  do IO<String>:
    saved : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
    Recover.check(mode, sender, saved, signed)

def record(+db: U32, +id: String, +hash: String, +signed: String) -> IO(String):
  do IO<String>:
    Store.execute(db, "INSERT OR IGNORE INTO evm_attempts(plan,txid,signed) VALUES(?,?,?)", [id, hash, signed])
    Store.scalar(db, "SELECT txid FROM evm_attempts WHERE plan=? AND txid=? AND lower(signed)=lower(?)", [id, hash, signed])

def attempt(checked: Maybe<&1, String & String>, submit: Bool, +db: U32, +id: String, sender: String) -> IO(String):
  match checked submit:
    case Some{(hash, raw)} _:
      record(db, id, hash, raw)
    case None{} False{}:
      Store.scalar(db, "SELECT coalesce(max(txid),'') FROM evm_attempts WHERE plan=?", [id])
    case None{} True{}:
      do IO<String>:
        +signed : String <- Input.stdin()
        hash : String <- validate(A.Human{}, db, id, sender, signed)
        record(db, id, hash, signed)

def acknowledge(swap: Bool, reply: Core.Reply, hash: String) -> IO(String):
  match swap reply:
    case True{} Done{value}: IO.pure(String,Bool.pick(String,Core.equals(value,hash),"submitted","prepared"))
    case True{} Fail{_}: IO.pure(String,"prepared")
    case False{} other:
      do IO<String>:
        ack : Json.Val <- Rpc.require(other)
        Input.check(Core.equals(ack, hash), "Unexpected submission hash")
        return "submitted"

def recheck(+db: U32, +id: String, +node: Core.Node, +net: I.Network, +sender: String, nonce: String, +text: String, +exchange: Bool) -> IO(Unit):
  do IO<Unit>:
    +block : String <- Bool.pick(Unit -> IO(String),exchange || I.rollup(net),_ => E.block(node,"latest"),_ => IO.pure(String,""))(Unit{})
    Rollup.recheck(I.rollup(net),id,block,net,db,node,sender,nonce,text)
    Bool.pick(Unit -> IO(Unit),exchange,_ => do IO<Unit>:
      p : S.Payment <- Speed.decode(db,id,net,sender,text)
      saved : String <- Speed.simulate(db,id,id,net,node,block,p)
      Input.check(String.eq(saved,text),"Simulation does not match the saved request"),_ => IO.pure(Unit,Unit{}))(Unit{})

def exchange(+text: String) -> Bool:
  String.starts_with(text,"swap:") || String.starts_with(text,"vault:")

def send(decision: R.Decision, +db: U32, +id: String, +node: Core.Node, +net: I.Network) -> IO(String):
  match decision:
    case R.Report{status}:
      IO.pure(String, status)
    case R.Post{R.Saved{+sender, nonce, hash, raw}}:
      do IO<String>:
        version : String <- Store.scalar(db, "SELECT CAST(data_version AS TEXT) FROM pragma_data_version", [])
        Store.execute(db, "UPDATE evm_plans SET state='prepared' WHERE id=?", [id])
        Store.execute(db, "COMMIT", [])
        Store.execute(db, "BEGIN IMMEDIATE", [])
        current : String <- Store.scalar(db, "SELECT CAST(data_version AS TEXT) FROM pragma_data_version", [])
        Input.check(String.eq(version, current), "Wallet changed. Check the payment status again")
        +saved : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
        Token.recheck(String.starts_with(saved, "erc20:") || String.starts_with(saved,"approve:"), saved, db, id, node)
        +swap : Bool = exchange(saved)
        recheck(db,id,node,net,sender,nonce,saved,swap)
        reply : Core.Reply <- Core.request(node,"eth_sendRawTransaction",[W.string(raw)],10)
        acknowledge(swap,reply,hash)

def finish_winner(own: Bool, mode: A.Mode, hash: String, state: String, message: String) -> IO(Unit):
  match own mode:
    case False{} A.Submit{identity}: A.fail(Unit, A.Submit{identity}, message)
    case _ other: A.done(other, hash, state, message)

def canonical(ok: Bool, grant: Bool, mode: A.Mode, +db: U32, id: String) -> IO(Unit):
  match ok grant:
    case True{} _: IO.pure(Unit,Unit{})
    case False{} True{}: Token.moved(Unit,mode,db,id)
    case False{} False{}: A.fail(Unit,mode,"Family status is unknown. The receipt is not canonical")

def winner(+mode: A.Mode, +db: U32, +node: Core.Node, +id: String, +receipt: O.Receipt, +net: I.Network) -> IO(Unit):
  O.Receipt{+plan, +hash, +success, +height, +block, _} = receipt
  do IO<Unit>:
    decimal : String <- E.decimal(height)
    current : String <- E.block(node, height)
    +text : String <- Store.scalar(db,"SELECT raw FROM evm_plans WHERE id=?",[plan])
    +grant : Bool = String.starts_with(text,"approve:")
    canonical(String.eq(current,block),grant,mode,db,plan)
    extra : String <- Token.settlement(grant,mode,db,node,plan,text,success,height,block)
    +state : String = Bool.pick(String, success, "confirmed at ", "failed at ") ++ decimal ++ " " ++ block
    fee : String <- Rollup.settle(I.rollup(net),mode,db,node,net,text,state,receipt)
    swap : String <- Settlement.settle(exchange(text),mode,db,node,net,text,state,receipt)
    replaced : String <- Store.scalar(db,"SELECT CASE WHEN id<>?2 AND raw GLOB 'vault:*' THEN '; vault request replaced by plan '||?2 WHEN id<>?2 AND raw GLOB 'swap:*' THEN '; swap replaced by plan '||?2 ELSE '' END FROM evm_plans WHERE id=?1",[id,plan])
    Store.execute(db, "UPDATE evm_plans SET state=CASE WHEN id=?1 THEN ?2 ELSE 'nonce conflict' END WHERE id IN (SELECT id FROM family WHERE txid IS NOT NULL)", [plan, state])
    Store.finish(db)
    +message : String = hash ++ " " ++ state ++ " plan " ++ plan ++ extra ++ fee ++ replaced ++ swap
    finish_winner(String.eq(id, plan), mode, hash, state, message)

def settle(mode: A.Mode, +db: U32, node: Core.Node, id: String, hash: String, result: O.Outcome, net: I.Network) -> IO(Unit):
  match result:
    case O.Own{r}: winner(mode, db, node, id, r, net)
    case O.Other{r}: winner(mode, db, node, id, r, net)
    case O.Consumed{}:
      do IO<Unit>:
        Store.execute(db, "UPDATE evm_plans SET state='nonce conflict' WHERE id IN (SELECT id FROM family WHERE txid IS NOT NULL)", [])
        Store.finish(db)
        A.done(mode, hash, "nonce conflict", "nonce conflict: nonce consumed; winner unknown without a family receipt")
    case _: A.fail(Unit, mode, "Family status is unknown. Inconsistent node responses")

def active(+mode: A.Mode, +db: U32, node: Core.Node, +id: String, +hash: String, sender: String, +nonce: String, submit: Bool, +net: I.Network, +pool: String, +current: String, latest: String, eligible: Bool) -> IO(Unit):
  do IO<Unit>:
    earlier : String <- Store.scalar(db, "SELECT CASE WHEN EXISTS(SELECT 1 FROM family f JOIN evm_plans e ON e.id=?1 WHERE e.kind IN ('speed-up','cancellation') AND f.original=e.original AND f.seq<e.rowid AND instr(?2,f.txid)>0) THEN 'yes' ELSE 'no' END", [id, pool])
    +check : String = Bool.pick(String, String.eq(earlier, "yes") && Bool.not(String.eq(current, nonce)), latest, current)
    raw : String <- Store.scalar(db, "SELECT coalesce(max(signed),'') FROM evm_attempts WHERE plan=?", [id])
    observation : R.Observation = Bool.pick(R.Observation, eligible, R.Missing{check}, R.Known{"pending"})
    +state : String <- send(R.decide(observation, submit, R.Saved{sender, nonce, hash, raw}), db, id, node, net)
    Store.execute(db, "UPDATE evm_plans SET state=CASE WHEN id=?1 THEN ?2 WHEN id IN (SELECT id FROM family WHERE instr(?3,txid)>0) THEN 'pending' ELSE 'prepared' END WHERE id IN (SELECT id FROM family WHERE txid IS NOT NULL)", [id, state, pool])
    Store.finish(db)
    +extra : String = Bool.pick(String, String.eq(state, "submitted") || String.is_empty(pool) || String.eq(pool, " " ++ hash), "", "; pending" ++ pool)
    caveat : String = Bool.pick(String, Domain.hyper(net) && String.eq(state, "missing"), "; pending pool unknown", "")
    +unknown : Bool = String.eq(state,"prepared")
    status : String = Bool.pick(String,unknown,"submission unknown. Check evm-status before retrying the same signed bytes",state)
    A.done(mode, hash, Bool.pick(String,unknown,"attempting",state), Bool.pick(String, String.is_empty(hash), id ++ " unsigned" ++ Bool.pick(String, String.is_empty(pool), "; family status is unknown", ""), hash ++ " " ++ status) ++ extra ++ caveat)

def reconcile(mode: A.Mode, db: U32, node: Core.Node, id: String, hash: String, sender: String, nonce: String, submit: Bool, net: I.Network, view: Observe.View) -> IO(Unit):
  Observe.View{+result, pool, current, latest} = view
  match result:
    case O.Open{_}: active(mode, db, node, id, hash, sender, nonce, submit, net, pool, current, latest, O.eligible(result))
    case _: settle(mode, db, node, id, hash, result, net)

def process(+mode: A.Mode, checked: Maybe<&1, String & String>, +submit: Bool, +db: U32, file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans e JOIN profiles p ON p.name=e.name WHERE e.id=? AND lower(p.address)=e.sender", [id])
    +net : I.Network <- E.network(domain)
    Oracle.planned(I.rollup(net),db,id)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_attempts(plan TEXT PRIMARY KEY,txid TEXT UNIQUE,signed TEXT)", [])
    root : String <- Store.scalar(db, "SELECT genesis FROM evm_plans WHERE id=?", [id])
    +sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
    +nonce : String <- Store.scalar(db, "SELECT nonce FROM evm_plans WHERE id=?", [id])
    +node : Core.Node <- E.connect(db, net, port, root)
    +hash : String <- attempt(checked, submit, db, id, sender)
    Reserve.migrate(db)
    Store.execute(db, "CREATE TEMP TABLE family AS SELECT p.id,p.original,p.rowid AS seq,a.txid FROM evm_plans e JOIN evm_plans p USING(chain_id,sender,nonce) LEFT JOIN evm_attempts a ON a.plan=p.id WHERE e.id=?", [id])
    view : Observe.View <- Observe.family(mode, db, node, Domain.hyper(net), sender, nonce, hash, id)
    Store.payment_check(submit, db, "evm_plans", "id=? OR id IN (SELECT id FROM family WHERE txid IS NOT NULL)", id)
    reconcile(mode, db, node, id, hash, sender, nonce, submit, net, view)

def run(submit: Bool, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.plan(file, id, "evm_plans")
    process(A.Human{}, None{}, submit, db, file, id, port)
