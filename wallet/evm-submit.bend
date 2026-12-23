import Base
import ./approval.bend as A
import ./token-pay.bend as Token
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

def validate(+mode: A.Mode, +db: U32, +id: String, sender: String, +signed: String) -> IO(String):
  do IO<String>:
    saved : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
    Recover.check(mode, sender, saved, signed)

def record(+db: U32, +id: String, +hash: String, signed: String) -> IO(String):
  do IO<String>:
    Store.execute(db, "INSERT OR IGNORE INTO evm_attempts(plan,txid,signed) VALUES(?,?,?)", [id, hash, signed])
    Store.scalar(db, "SELECT txid FROM evm_attempts WHERE plan=? AND txid=?", [id, hash])

def attempt(checked: Maybe<&1, String & String>, submit: Bool, +db: U32, +id: String, sender: String) -> IO(String):
  match checked submit:
    case Some{(hash, raw)} _:
      record(db, id, hash, raw)
    case None{} False{}:
      do IO<String>:
        +hash : String <- Store.scalar(db, "SELECT coalesce(max(txid),'') FROM evm_attempts WHERE plan=?", [id])
        Input.check(Bool.not(String.is_empty(hash)), "No signed transaction saved for this plan. Its status is unknown")
        return hash
    case None{} True{}:
      do IO<String>:
        +signed : String <- Input.stdin()
        hash : String <- validate(A.Human{}, db, id, sender, signed)
        record(db, id, hash, signed)

def send(decision: R.Decision, +db: U32, +id: String, +node: Core.Node) -> IO(String):
  match decision:
    case R.Report{status}:
      IO.pure(String, status)
    case R.Post{R.Saved{_, _, hash, raw}}:
      do IO<String>:
        saved : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
        Token.recheck(String.starts_with(saved, "erc20:"), db, id, node)
        ack : Json.Val <- Rpc.get(node, "eth_sendRawTransaction", [W.string(raw)])
        Input.check(Core.equals(ack, hash), "Unexpected submission hash")
        return "submitted"

def pending(net: I.Network, missing: Bool, node: Core.Node, sender: String) -> IO(R.Observation):
  match missing:
    case False{}:
      IO.pure(R.Observation, R.Known{"pending"})
    case True{}:
      do IO<R.Observation>:
        current : String <- E.read(node, "eth_getTransactionCount", sender, E.tag(Domain.state_tag(net, None{})))
        return R.Missing{current}

def reconcile(net: I.Network, missing: Bool, +db: U32, +node: Core.Node, +sender: String, +hash: String, +doc: String) -> IO(R.Observation):
  match missing:
    case True{}:
      do IO<R.Observation>:
        tx : Json.Val <- Rpc.get(node, "eth_getTransactionByHash", [W.string(hash)])
        found : String <- Store.scalar(db, "SELECT CASE WHEN t='null' THEN 'missing' ELSE 'pending' END FROM (SELECT ? AS t) WHERE t='null' OR (t->>'hash'=? AND lower(t->>'from')=? AND json_type(t,'$.blockHash')='null')", [Rpc.json(tx), hash, sender])
        pending(net, String.eq(found, "missing"), node, sender)
    case False{}:
      do IO<R.Observation>:
        +height : String <- Store.scalar(db, "SELECT r->>'blockNumber' FROM (SELECT ? AS r) WHERE r->>'transactionHash'=? AND lower(r->>'from')=? AND r->>'status' IN ('0x0','0x1')", [doc, hash, sender])
        decimal : String <- E.decimal(height)
        canonical : String <- E.block(node, height)
        status : String <- Store.scalar(db, "SELECT (CASE r->>'status' WHEN '0x1' THEN 'confirmed' ELSE 'failed' END)||' at '||?2||' '||?3 FROM (SELECT ?1 AS r) WHERE r->>'blockHash'=?3", [doc, decimal, canonical])
        return R.Known{status}

def pending_sibling(hashes: List<&2, String>, found: Bool, +db: U32, +node: Core.Node, +sender: String) -> IO(Bool):
  match hashes found:
    case _ True{}: IO.pure(Bool, True{})
    case Nil{} False{}: IO.pure(Bool, False{})
    case Con{"", _} False{}: IO.pure(Bool, False{})
    case Con{+hash, rest} False{}:
      do IO<Bool>:
        tx : Json.Val <- Rpc.get(node, "eth_getTransactionByHash", [W.string(hash)])
        found : String <- Store.scalar(db, "SELECT CASE WHEN t->>'hash'=?2 AND lower(t->>'from')=?3 AND json_type(t,'$.blockHash')='null' THEN 'yes' ELSE 'no' END FROM (SELECT ?1 AS t)", [Rpc.json(tx), hash, sender])
        pending_sibling(rest, String.eq(found, "yes"), db, node, sender)

def latest(pending: Bool, node: Core.Node, sender: String, conflict: R.Observation) -> IO(R.Observation):
  match pending:
    case False{}: IO.pure(R.Observation, conflict)
    case True{}:
      do IO<R.Observation>:
        current : String <- E.read(node, "eth_getTransactionCount", sender, E.tag(Domain.Latest{}))
        return R.Missing{current}

def replacement(try: Bool, +db: U32, id: String, +node: Core.Node, +sender: String, conflict: R.Observation) -> IO(R.Observation):
  match try:
    case False{}: IO.pure(R.Observation, conflict)
    case True{}:
      do IO<R.Observation>:
        hashes : String <- Store.scalar(db, "SELECT coalesce(group_concat(a.txid,','),'') FROM evm_plans e JOIN evm_plans p ON e.original=p.original AND p.rowid<e.rowid JOIN evm_attempts a ON a.plan=p.id WHERE e.id=? AND e.kind IN ('speed-up','cancellation')", [id])
        pending : Bool <- pending_sibling(String.split(hashes, ','), False{}, db, node, sender)
        latest(pending, node, sender, conflict)

def resolve(+observation: R.Observation, submit: Bool, +db: U32, id: String, node: Core.Node, sender: String, nonce: String) -> IO(R.Observation):
  match observation submit:
    case R.Missing{current} True{}:
      do IO<R.Observation>:
        schema : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM pragma_table_info('evm_plans') WHERE name='kind'", [])
        replacement(Bool.not(String.eq(current, nonce)) && String.eq(schema, "1"), db, id, node, sender, observation)
    case _ _: IO.pure(R.Observation, observation)

def process(mode: A.Mode, checked: Maybe<&1, String & String>, +submit: Bool, +db: U32, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_attempts(plan TEXT PRIMARY KEY,txid TEXT UNIQUE,signed TEXT)", [])
    domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans e JOIN profiles p ON p.name=e.name WHERE e.id=? AND lower(p.address)=e.sender", [id])
    +net : I.Network <- E.network(domain)
    root : String <- Store.scalar(db, "SELECT genesis FROM evm_plans WHERE id=?", [id])
    +sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
    +nonce : String <- Store.scalar(db, "SELECT nonce FROM evm_plans WHERE id=?", [id])
    +node : Core.Node <- E.connect(db, net, port, root)
    +hash : String <- attempt(checked, submit, db, id, sender)
    Store.finish(db)
    +write : U32 <- Store.open(file)
    receipt : Json.Val <- Rpc.get(node, "eth_getTransactionReceipt", [W.string(hash)])
    +doc : String = Rpc.json(receipt)
    seen : R.Observation <- reconcile(net, String.eq(doc, "null"), write, node, sender, hash, doc)
    observation : R.Observation <- resolve(seen, submit, write, id, node, sender, nonce)
    raw : String <- Store.scalar(write, "SELECT signed FROM evm_attempts WHERE plan=? AND txid=?", [id, hash])
    +status : String <- send(R.decide(observation, submit, R.Saved{sender, nonce, hash, raw}), write, id, node)
    Store.execute(write, "UPDATE evm_plans SET state=? WHERE id=?", [status, id])
    Store.finish(write)
    A.done(mode, hash, status, hash ++ " " ++ status)

def run(submit: Bool, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.plan(file, id, "evm_plans")
    process(A.Human{}, None{}, submit, db, file, id, port)
