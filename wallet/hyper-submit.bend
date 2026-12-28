import Base
import ./approval.bend as A
import ./hyper.bend as H
import ./rpc.bend as Rpc
import ./result.bend as R
import ./store.bend as Store
import ./core.bend as Core
import ./recover.bend as Recover
import ./evm.bend as E
import ../preimage.bend as Typed
import ../hype/intent.bend as I
import ../hype/attempt.bend as Attempt
import ../hype/amount.bend as Amount
import ../bitcoin/tx.bend as Tx
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int

def keccak(xs: D.Octets) -> IO(D.Octets):
  Recover.digest(Tx.to_bytes(xs))

def parsed(value: Maybe<&1, Json.Val>) -> IO(Json.Val):
  match value:
    case Some{v}:
      IO.pure(Json.Val, v)
    case None{}:
      IO.die(Json.Val, 1, "Invalid exchange request")

def parse(doc: String) -> IO(Json.Val):
  parsed(Json.parse.strict.unique.bytes(Bytes.from_string(doc), 8))

def field(mode: A.Mode, db: U32, sql: String, values: List<&2, String>) -> IO(String):
  match mode:
    case A.Human{}: Store.scalar(db, sql, values)
    case other: R.scalar(db, A.command(other), sql, values)

def checked(+mode: A.Mode, +db: U32, +id: String, main: Bool, sender: String, +raw: String) -> IO(String):
  do IO<String>:
    A.check(mode, Nat.is_le(String.length(raw), 2048n), "Oversize HyperCore request")
    saved : String <- field(mode, db, "SELECT action FROM hyper_plans WHERE id=?", [id])
    +action : String <- field(mode, db, "SELECT ?1->'action' WHERE json_valid(?1)", [raw])
    A.check(mode, String.eq(saved, action), "Modified HyperCore action")
    dest : String <- field(mode, db, "SELECT ?1->>'destination'", [action])
    amount : String <- field(mode, db, "SELECT ?1->>'amount'", [action])
    time : String <- field(mode, db, "SELECT ?1->'time'", [action])
    +a : I.Action <- A.pass(I.Action, mode, I.from_wire(main, dest, amount, time))
    +r : String <- field(mode, db, "SELECT ?1->>'$.signature.r'", [raw])
    +s : String <- field(mode, db, "SELECT ?1->>'$.signature.s'", [raw])
    parity : String <- field(mode, db, "SELECT ?1->'$.signature.v' WHERE ?1->>'$.signature.v' IN (27,28)", [raw])
    +v : Nat <- A.require(Nat, mode, Nat.read(parity), "Invalid signature parity")
    A.check(mode, String.eq(raw, I.request(a, String.drop(r, 2n), String.drop(s, 2n), v)), "Unexpected exchange envelope")
    x : D.Octets <- E.parse_quantity(mode, r)
    y : D.Octets <- E.parse_quantity(mode, s)
    hash : D.Octets <- Typed.digest_parts(~keccak, I.signing(a))
    sig : D.Octets = List.append(&2, Nat, Recover.pad(x, 32n), List.append(&2, Nat, Recover.pad(y, 32n), [Nat.sub(v, 27n)]))
    recovered : String <- Recover.address(mode, Tx.to_bytes(List.append(&2, Nat, hash, sig)))
    A.check(mode, String.eq(sender, recovered), "Wrong HyperCore signer")
    return raw

def record(next: Attempt.State, db: U32, id: String) -> IO(Unit):
  match next:
    case Attempt.Unposted{}:
      IO.pure(Unit, Unit{})
    case Attempt.Attempted{}:
      Store.execute(db, "UPDATE hyper_plans SET state='ambiguous' WHERE id=? AND state='prepared'", [id])

def exchange(mode: A.Mode, +db: U32, +file: String, +id: String, node: Core.Node, text: String) -> IO(Unit):
  do IO<Unit>:
    data : Json.Val <- parse(text)
    _ : String <- Store.scalar(db, "SELECT id FROM hyper_plans WHERE id=? AND abs(nonce-CAST(strftime('%s','now') AS INTEGER)*1000)<=300000", [id])
    Store.finish(db)
    reply : String <- H.post(node, "exchange", data)
    +write : U32 <- Store.open(file)
    +status : String <- Store.scalar(write, "SELECT CASE WHEN ?1->>'status'='ok' AND ?1->>'$.response.type'='default' THEN 'accepted' WHEN ?1->>'status'='err' AND json_type(?1,'$.response')='text' AND lower(?1->>'response') NOT LIKE '%duplicate%' AND lower(?1->>'response') NOT LIKE '%nonce%' THEN 'rejected' ELSE 'ambiguous' END", [reply])
    Store.execute(write, "UPDATE hyper_plans SET state=? WHERE id=? AND state='ambiguous'", [status, id])
    Store.finish(write)
    A.done(mode, "", status, status)

def evidence(found: Bool, +db: U32, +main: Bool, +delta: String) -> IO(Maybe<&2, Attempt.Transfer>):
  match found:
    case False{}:
      IO.pure(Maybe<&2, Attempt.Transfer>, None{})
    case True{}:
      do IO<Maybe<&2, Attempt.Transfer>>:
        user : String <- Store.scalar(db, "SELECT lower(?1->>'user')", [delta])
        nonce : String <- Store.scalar(db, "SELECT ?1->'nonce'", [delta])
        recipient : String <- Store.scalar(db, "SELECT lower(?1->>'destination')", [delta])
        amount : String <- Store.scalar(db, "SELECT ?1->>'amount'", [delta])
        units : Int.U64 <- Amount.parse(amount)
        return Some{Attempt.Transfer{I.chain(main), I.token(main), user, nonce, recipient, Int.U64.show(units)}}

def update(confirmed: Bool, db: U32, id: String) -> IO(Unit):
  match confirmed:
    case True{}:
      Store.execute(db, "UPDATE hyper_plans SET state='confirmed' WHERE id=? AND state<>'confirmed'", [id])
    case False{}:
      IO.pure(Unit, Unit{})

def confirm(+db: U32, +id: String, main: Bool, +sender: String, doc: String) -> IO(Unit):
  do IO<Unit>:
    +action : String <- Store.scalar(db, "SELECT action FROM hyper_plans WHERE id=? AND action->>'time'=nonce", [id])
    chain : String <- Store.scalar(db, "SELECT ?1->>'hyperliquidChain'", [action])
    token : String <- Store.scalar(db, "SELECT ?1->>'token'", [action])
    +nonce : String <- Store.scalar(db, "SELECT ?1->'time'", [action])
    recipient : String <- Store.scalar(db, "SELECT ?1->>'destination'", [action])
    amount : String <- Store.scalar(db, "SELECT ?1->>'amount'", [action])
    units : Int.U64 <- Amount.parse(amount)
    plan : Attempt.Transfer = Attempt.Transfer{chain, token, sender, nonce, recipient, Int.U64.show(units)}
    +delta : String <- Store.scalar(db, "SELECT coalesce(min(value->'delta'),'') FROM json_each(?1) WHERE value->>'$.delta.type'='spotTransfer' AND value->>'$.delta.token'='HYPE' AND lower(value->>'$.delta.user')=?2 AND value->'$.delta.nonce'=?3 AND json_type(value,'$.delta.nonce')='integer' AND json_type(value,'$.delta.destination')='text' AND json_type(value,'$.delta.amount')='text' HAVING json_type(?1)='array' AND count(*)<=1", [doc, sender, nonce])
    observed : Maybe<&2, Attempt.Transfer> <- evidence(Bool.not(String.is_empty(delta)), db, main, delta)
    +prior : String <- Store.scalar(db, "SELECT state FROM hyper_plans WHERE id=?", [id])
    confirmed : Bool = Attempt.settled(String.eq(prior, "confirmed"), plan, observed)
    update(confirmed, db, id)

def dispatch(decision: Attempt.Decision, +db: U32, file: String, +id: String, node: Core.Node, main: Bool, +sender: String) -> IO(Unit):
  match decision:
    case Attempt.Decision{True{}, next}:
      do IO<Unit>:
        record(next, db, id)
        raw : String <- Input.stdin()
        text : String <- checked(A.Human{}, db, id, main, sender, raw)
        exchange(A.Human{}, db, file, id, node, text)
    case Attempt.Decision{False{}, next}:
      do IO<Unit>:
        record(next, db, id)
        start : String <- Store.scalar(db, "SELECT CAST(max(0,nonce-300000) AS TEXT) FROM hyper_plans WHERE id=?", [id])
        since : Nat <- Input.require(Nat, Nat.read(start), "Invalid nonce")
        doc : String <- H.ledger(node, sender, since)
        confirm(db, id, main, sender, doc)
        Store.payment_check(False{}, db, "hyper_plans", "id=?", id)
        status : String <- Store.scalar(db, "SELECT state FROM hyper_plans WHERE id=?", [id])
        Store.finish(db)
        IO.print(status)

def run(submit: Bool, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.plan(file, id, "hyper_plans")
    network : String <- Store.scalar(db, "SELECT network FROM hyper_plans WHERE id=?", [id])
    +main : Bool = String.eq(network, "mainnet")
    sender : String <- Store.scalar(db, "SELECT sender FROM hyper_plans WHERE id=?", [id])
    state : String <- Store.scalar(db, "SELECT state FROM hyper_plans WHERE id=?", [id])
    +node : Core.Node <- Rpc.loopback(port)
    _ : String <- H.metadata(db, node, main)
    decision : Attempt.Decision = Attempt.decide(submit, Bool.pick(Attempt.State, String.eq(state, "prepared"), Attempt.Unposted{}, Attempt.Attempted{}))
    dispatch(decision, db, file, id, node, main, sender)

def submit(mode: A.Mode, +db: U32, file: String, +id: String, port: String, main: Bool, text: String) -> IO(Unit):
  do IO<Unit>:
    +node : Core.Node <- Rpc.loopback(port)
    _ : String <- H.metadata(db, node, main)
    record(Attempt.Attempted{}, db, id)
    exchange(mode, db, file, id, node, text)
