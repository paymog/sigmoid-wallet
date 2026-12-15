import Base
import ./token-pay.bend as Token
import ./evm.bend as E
import ./rpc.bend as Rpc
import ./core.bend as Core
import ./watch.bend as W
import ./store.bend as Store
import ./recover.bend as Recover
import ../evm/intent.bend as I
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json

type Payment is Data:
  Payment{node: Core.Node, sender: String, nonce: String, txid: String}

def attempt(submit: Bool, +db: U32, +id: String, sender: String) -> IO(String):
  match submit:
    case False{}:
      Store.scalar(db, "SELECT txid FROM evm_attempts WHERE plan=?", [id])
    case True{}:
      do IO<String>:
        +signed : String <- Input.stdin()
        saved : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
        +hash : String <- Recover.check(sender, saved, signed)
        Store.execute(db, "INSERT OR IGNORE INTO evm_attempts(plan,txid,signed) VALUES(?,?,?)", [id, hash, signed])
        Store.scalar(db, "SELECT txid FROM evm_attempts WHERE plan=? AND txid=?", [id, hash])

def send(submit: Bool, free: Bool, +db: U32, +id: String, +node: Core.Node, hash: String) -> IO(String):
  match submit free:
    case _ False{}:
      IO.pure(String, "nonce conflict")
    case False{} True{}:
      IO.pure(String, "missing")
    case True{} True{}:
      do IO<String>:
        saved : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
        Token.recheck(String.starts_with(saved, "erc20:"), db, id, node)
        raw : String <- Store.scalar(db, "SELECT signed FROM evm_attempts WHERE plan=?", [id])
        ack : Json.Val <- Rpc.get(node, "eth_sendRawTransaction", [W.string(raw)])
        Input.check(Core.equals(ack, hash), "Unexpected submission hash")
        return "submitted"

def pending(missing: Bool, submit: Bool, db: U32, id: String, payment: Payment) -> IO(String):
  match missing:
    case False{}:
      IO.pure(String, "pending")
    case True{}:
      Payment{+node, sender, nonce, hash} = payment
      do IO<String>:
        current : String <- E.read(node, "eth_getTransactionCount", sender, W.string("pending"))
        send(submit, String.eq(current, nonce), db, id, node, hash)

def reconcile(missing: Bool, submit: Bool, +db: U32, +id: String, +payment: Payment, +doc: String) -> IO(String):
  match missing payment:
    case True{} Payment{node, sender, _, hash}:
      do IO<String>:
        tx : Json.Val <- Rpc.get(node, "eth_getTransactionByHash", [W.string(hash)])
        found : String <- Store.scalar(db, "SELECT CASE WHEN t='null' THEN 'missing' ELSE 'pending' END FROM (SELECT ? AS t) WHERE t='null' OR (t->>'hash'=? AND lower(t->>'from')=? AND json_type(t,'$.blockHash')='null')", [Rpc.json(tx), hash, sender])
        pending(String.eq(found, "missing"), submit, db, id, payment)
    case False{} Payment{node, sender, _, hash}:
      do IO<String>:
        +height : String <- Store.scalar(db, "SELECT r->>'blockNumber' FROM (SELECT ? AS r) WHERE r->>'transactionHash'=? AND lower(r->>'from')=? AND r->>'status' IN ('0x0','0x1')", [doc, hash, sender])
        decimal : String <- E.decimal(height)
        canonical : String <- E.block(node, height)
        Store.scalar(db, "SELECT (CASE r->>'status' WHEN '0x1' THEN 'confirmed' ELSE 'failed' END)||' at '||?2||' '||?3 FROM (SELECT ?1 AS r) WHERE r->>'blockHash'=?3", [doc, decimal, canonical])

def run(+submit: Bool, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_attempts(plan TEXT PRIMARY KEY,txid TEXT UNIQUE,signed TEXT)", [])
    domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans e JOIN profiles p ON p.name=e.name WHERE e.id=? AND lower(p.address)=e.sender", [id])
    net : I.Network <- E.network(domain)
    root : String <- Store.scalar(db, "SELECT genesis FROM evm_plans WHERE id=?", [id])
    +sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
    nonce : String <- Store.scalar(db, "SELECT nonce FROM evm_plans WHERE id=?", [id])
    +node : Core.Node <- E.connect(net, port, root)
    +hash : String <- attempt(submit, db, id, sender)
    Store.finish(db)
    +write : U32 <- Store.open(file)
    receipt : Json.Val <- Rpc.get(node, "eth_getTransactionReceipt", [W.string(hash)])
    +doc : String = Rpc.json(receipt)
    +status : String <- reconcile(String.eq(doc, "null"), submit, write, id, Payment{node, sender, nonce, hash}, doc)
    Store.execute(write, "UPDATE evm_plans SET state=? WHERE id=?", [status, id])
    Store.finish(write)
    IO.print(hash ++ " " ++ status)
