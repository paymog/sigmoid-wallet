import Base
import ./hyper.bend as H
import ./rpc.bend as Rpc
import ./store.bend as Store
import ./core.bend as Core
import ./recover.bend as Recover
import ./evm.bend as E
import ../hype/preimage.bend as Typed
import ../hype/intent.bend as I
import ../hype/attempt.bend as A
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

def checked(+db: U32, +id: String, main: Bool, sender: String) -> IO(String):
  do IO<String>:
    +raw : String <- Input.stdin()
    Input.check(Nat.is_le(String.length(raw), 2048n), "Oversize HyperCore request")
    saved : String <- Store.scalar(db, "SELECT action FROM hyper_plans WHERE id=?", [id])
    +action : String <- Store.scalar(db, "SELECT ?1->'action' WHERE json_valid(?1)", [raw])
    Input.check(String.eq(saved, action), "Modified HyperCore action")
    dest : String <- Store.scalar(db, "SELECT ?1->>'destination'", [action])
    amount : String <- Store.scalar(db, "SELECT ?1->>'amount'", [action])
    time : String <- Store.scalar(db, "SELECT ?1->'time'", [action])
    +a : I.Action <- IO.pass(I.Action, I.from_wire(main, dest, amount, time))
    +r : String <- Store.scalar(db, "SELECT ?1->>'$.signature.r'", [raw])
    +s : String <- Store.scalar(db, "SELECT ?1->>'$.signature.s'", [raw])
    parity : String <- Store.scalar(db, "SELECT ?1->'$.signature.v' WHERE ?1->>'$.signature.v' IN (27,28)", [raw])
    +v : Nat <- Input.require(Nat, Nat.read(parity), "Invalid signature parity")
    Input.check(String.eq(raw, I.request(a, String.drop(r, 2n), String.drop(s, 2n), v)), "Unexpected exchange envelope")
    x : D.Octets <- E.quantity(r)
    y : D.Octets <- E.quantity(s)
    hash : D.Octets <- Typed.digest(~keccak, a)
    sig : D.Octets = List.append(&2, Nat, Recover.pad(x, 32n), List.append(&2, Nat, Recover.pad(y, 32n), [Nat.sub(v, 27n)]))
    recovered : String <- Recover.address(Tx.to_bytes(List.append(&2, Nat, hash, sig)))
    Input.check(String.eq(sender, recovered), "Wrong HyperCore signer")
    return raw

def record(next: A.State, db: U32, id: String) -> IO(Unit):
  match next:
    case A.Unposted{}:
      IO.pure(Unit, Unit{})
    case A.Attempted{}:
      Store.execute(db, "UPDATE hyper_plans SET state='ambiguous' WHERE id=? AND state='prepared'", [id])

def exchange(+db: U32, +file: String, +id: String, node: Core.Node, main: Bool, sender: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- checked(db, id, main, sender)
    data : Json.Val <- parse(text)
    _ : String <- Store.scalar(db, "SELECT id FROM hyper_plans WHERE id=? AND abs(nonce-CAST(strftime('%s','now') AS INTEGER)*1000)<=300000", [id])
    Store.finish(db)
    reply : String <- H.post(node, "exchange", data)
    +write : U32 <- Store.open(file)
    +status : String <- Store.scalar(write, "SELECT CASE WHEN ?1->>'status'='ok' AND ?1->>'$.response.type'='default' THEN 'accepted' WHEN ?1->>'status'='err' AND json_type(?1,'$.response')='text' AND lower(?1->>'response') NOT LIKE '%duplicate%' AND lower(?1->>'response') NOT LIKE '%nonce%' THEN 'rejected' ELSE 'ambiguous' END", [reply])
    Store.execute(write, "UPDATE hyper_plans SET state=? WHERE id=? AND state='ambiguous'", [status, id])
    Store.finish(write)
    IO.print(status)

def evidence(found: Bool, +db: U32, +main: Bool, +delta: String) -> IO(Maybe<&2, A.Transfer>):
  match found:
    case False{}:
      IO.pure(Maybe<&2, A.Transfer>, None{})
    case True{}:
      do IO<Maybe<&2, A.Transfer>>:
        user : String <- Store.scalar(db, "SELECT lower(?1->>'user')", [delta])
        nonce : String <- Store.scalar(db, "SELECT ?1->'nonce'", [delta])
        recipient : String <- Store.scalar(db, "SELECT lower(?1->>'destination')", [delta])
        amount : String <- Store.scalar(db, "SELECT ?1->>'amount'", [delta])
        units : Int.U64 <- Amount.parse(amount)
        return Some{A.Transfer{I.chain(main), I.token(main), user, nonce, recipient, Int.U64.show(units)}}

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
    plan : A.Transfer = A.Transfer{chain, token, sender, nonce, recipient, Int.U64.show(units)}
    +delta : String <- Store.scalar(db, "SELECT coalesce(min(value->'delta'),'') FROM json_each(?1) WHERE value->>'$.delta.type'='spotTransfer' AND value->>'$.delta.token'='HYPE' AND lower(value->>'$.delta.user')=?2 AND value->'$.delta.nonce'=?3 AND json_type(value,'$.delta.nonce')='integer' AND json_type(value,'$.delta.destination')='text' AND json_type(value,'$.delta.amount')='text' HAVING json_type(?1)='array' AND count(*)<=1", [doc, sender, nonce])
    observed : Maybe<&2, A.Transfer> <- evidence(Bool.not(String.is_empty(delta)), db, main, delta)
    +prior : String <- Store.scalar(db, "SELECT state FROM hyper_plans WHERE id=?", [id])
    confirmed : Bool = A.settled(String.eq(prior, "confirmed"), plan, observed)
    update(confirmed, db, id)

def dispatch(decision: A.Decision, +db: U32, file: String, +id: String, node: Core.Node, main: Bool, +sender: String) -> IO(Unit):
  match decision:
    case A.Decision{True{}, next}:
      do IO<Unit>:
        record(next, db, id)
        exchange(db, file, id, node, main, sender)
    case A.Decision{False{}, next}:
      do IO<Unit>:
        record(next, db, id)
        start : String <- Store.scalar(db, "SELECT CAST(max(0,nonce-300000) AS TEXT) FROM hyper_plans WHERE id=?", [id])
        since : Nat <- Input.require(Nat, Nat.read(start), "Invalid nonce")
        doc : String <- H.ledger(node, sender, since)
        confirm(db, id, main, sender, doc)
        status : String <- Store.scalar(db, "SELECT state FROM hyper_plans WHERE id=?", [id])
        Store.finish(db)
        IO.print(status)

def run(submit: Bool, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    network : String <- Store.scalar(db, "SELECT network FROM hyper_plans WHERE id=?", [id])
    +main : Bool = String.eq(network, "mainnet")
    sender : String <- Store.scalar(db, "SELECT sender FROM hyper_plans WHERE id=?", [id])
    state : String <- Store.scalar(db, "SELECT state FROM hyper_plans WHERE id=?", [id])
    +node : Core.Node <- Rpc.loopback(port)
    _ : String <- H.metadata(db, node, main)
    decision : A.Decision = A.decide(submit, Bool.pick(A.State, String.eq(state, "prepared"), A.Unposted{}, A.Attempted{}))
    dispatch(decision, db, file, id, node, main, sender)
