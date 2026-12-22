import Base
import ./approval.bend as A
import ./submission.bend as S
import ./store.bend as Store
import ./tracking.bend as Tracking
import ./core.bend as Core
import ./watch.bend as Watch
import ./public.bend as Public
import ../bitcoin/tx.bend as Tx
import ../input.bend as Input
import ../decoding.bend as Decode
import bend-kit-json@0.7.3.3/json.bend as Json

def scan(node: Core.Node, parts: List<&2, String>) -> IO(Core.Node):
  match parts:
    case [_, _, _, wallet]:
      Watch.wallet(node, wallet)
    case _:
      IO.die(Core.Node, 1, "Invalid scan. Run sync")

def account(+db: U32, node: Core.Node, id: String) -> IO(Core.Node):
  do IO<Core.Node>:
    stamp : String <- Store.scalar(db, "SELECT stamp FROM plans JOIN descriptors USING(name) JOIN scans ON scans.desc=descriptors.receive WHERE plans.id=?", [id])
    scan(node, String.split(stamp, ':'))

def known(reply: Core.Reply, hash: String) -> IO(Bool):
  match reply:
    case Fail{Core.Rejected{}}:
      IO.pure(Bool, False{})
    case Fail{err}:
      IO.die(Bool, 1, Core.message(err))
    case Done{value}:
      do IO<Bool>:
        Core.expect(Json.get(value, "txid"), hash)
        return True{}

def lookup(node: Core.Node, +hash: String) -> IO(Bool):
  do IO<Bool>:
    reply : Core.Reply <- Core.call(node, "gettransaction", [Watch.string(hash), Json.Flag{True{}}])
    known(reply, hash)

def receipt(reply: Core.Reply, wallet: Core.Node, hash: String) -> IO(Unit):
  match reply:
    case Done{value}:
      Core.expect(Some{value}, hash)
    case Fail{_}:
      do IO<Unit>:
        found : Bool <- lookup(wallet, hash)
        Input.check(found, "Submission unconfirmed. Retry broadcast with the same plan and bytes")

def send(found: Bool, node: Core.Node, wallet: Core.Node, hash: String, raw: String) -> IO(Unit):
  match found:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        reply : Core.Reply <- Core.call(node, "sendrawtransaction", [Watch.string(raw)])
        receipt(reply, wallet, hash)

def submit(mode: A.Mode, +file: String, +id: String, +node: Core.Node, +hash: String, +raw: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    +wallet : Core.Node <- account(db, node, id)
    state : String <- Store.scalar(db, "SELECT state FROM plans WHERE id=?", [id])
    found : Bool <- lookup(wallet, hash)
    send(String.eq(state, "submitted") || found, node, wallet, hash, raw)
    Store.execute(db, "UPDATE plans SET state='submitted' WHERE id=?", [id])
    Store.finish(db)
    A.done(mode, hash, "submitted", hash)

def authorized(mode: A.Mode, +db: U32, file: String, +id: String, network: String, node: Core.Node, supplied: String) -> IO(Unit):
  do IO<Unit>:
    Tracking.schema(db)
    saved : String <- Store.scalar(db, "SELECT network FROM plans WHERE id=? AND state IN ('prepared','attempting','submitted')", [id])
    +raw : String <- Store.scalar(db, "SELECT raw FROM checked WHERE plan=?", [id])
    Input.check(S.authorized(saved, network, raw, supplied), "Wrong network or unchecked transaction")
    bytes : List<&2, Nat> <- Input.require(List<&2, Nat>, Decode.hex(raw), "Invalid checked hex")
    tx : Tx.Tx <- Input.require(Tx.Tx, Tx.parse(bytes), "Invalid checked transaction")
    hash : List<&2, Nat> <- Public.txid(tx)
    +txid : String = Decode.hex_encode(List.reverse(&2, Nat, hash))
    Store.execute(db, "INSERT OR IGNORE INTO submissions VALUES(?,?)", [id, txid])
    expected : String <- Store.scalar(db, "SELECT txid FROM submissions WHERE plan=?", [id])
    Input.check(String.eq(expected, txid), "Submission ID mismatch")
    Store.execute(db, "UPDATE plans SET state='attempting' WHERE id=? AND state='prepared'", [id])
    Store.finish(db)
    submit(mode, file, id, node, txid, raw)

def run(+file: String, +id: String, +network: String, port: String, cookie: String) -> IO(Unit):
  do IO<Unit>:
    supplied : String <- Input.stdin()
    node : Core.Node <- Core.connect(network, port, cookie)
    +db : U32 <- Store.plan(file, id, "plans")
    authorized(A.Human{}, db, file, id, network, node, supplied)
