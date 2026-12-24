import Base
import ./approval.bend as A
import ./sol-retry.bend as Retry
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
    +msg : String <- Store.scalar(db, "SELECT message FROM sol_plans WHERE id=?", [id])
    saved : D.Octets <- A.require(D.Octets, mode, D.base64(String.drop(msg, Bool.pick(Nat, String.starts_with(msg, "spl:"), 4n, 0n))), "Invalid saved message")
    +body : D.Octets = List.drop(&2, Nat, raw, 1n)
    +sig : D.Octets = List.take(&2, Nat, body, 64n)
    A.check(mode, Nat.is_eq(List.length(&2, Nat, sig), 64n) && R.matches(saved, sig, raw), "Modified Solana message")
    verify(mode, Tx.to_bytes(List.append(&2, Nat, key, body)))
    return Sol.encode(sig)

def record(+db: U32, +id: String, +signature: String, text: String) -> IO(String):
  do IO<String>:
    Store.execute(db, "INSERT OR IGNORE INTO sol_attempts(plan,signature,raw) VALUES(?,?,?)", [id, signature, text])
    Store.scalar(db, "SELECT signature FROM sol_attempts WHERE plan=? AND signature=?", [id, signature])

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
        options : Json.Val = Json.Obj{[(Json.utf8("encoding"), W.string("base64")), (Json.utf8("skipPreflight"), Json.Flag{False{}}), (Json.utf8("preflightCommitment"), W.string("finalized"))]}
        result : Json.Val <- Rpc.get(node, "sendTransaction", [W.string(raw), options])
        Input.check(Core.equals(result, signature), "Unexpected Solana signature")
        return "submitted"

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

def process(mode: A.Mode, checked: Maybe<&1, String & String>, +submit: Bool, +db: U32, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    network : String <- Store.scalar(db, "SELECT network FROM sol_plans WHERE id=?", [id])
    +node : Core.Node <- S.connect(network, port)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS sol_attempts(plan TEXT PRIMARY KEY,signature TEXT UNIQUE,raw TEXT,state TEXT)", [])
    +signature : String <- attempt(checked, submit, db, id)
    Store.execute(db, "UPDATE sol_attempts SET state=NULL WHERE plan=? AND ?='yes'", [id, Bool.pick(String, submit, "yes", "no")])
    Store.finish(db)
    +write : U32 <- Store.open(file)
    result : Json.Val <- Rpc.get(node, "getSignatureStatuses", [Json.Arr{[W.string(signature)]}, Json.Obj{[(Json.utf8("searchTransactionHistory"), Json.Flag{True{}})]}])
    +state : String <- Store.scalar(write, "SELECT CASE WHEN s='null' THEN 'missing' WHEN json_type(s,'$.err')='null' THEN s->>'confirmationStatus' ELSE 'failed' END FROM (SELECT ?1->'$.value[0]' AS s) WHERE json_array_length(?1,'$.value')=1 AND (s='null' OR (s->>'confirmationStatus' IN ('processed','confirmed','finalized') AND json_type(s,'$.err') IN ('object','text','null')))", [Rpc.json(result)])
    +status : String <- reconcile(String.eq(state, "missing"), state, submit, write, id, node, signature)
    Store.execute(write, "UPDATE sol_attempts SET state=? WHERE plan=?", [status, id])
    Store.payment_check(submit, write, "sol_plans", "id=?", id)
    Store.finish(write)
    A.done(mode, signature, status, signature ++ " " ++ status)

def run(submit: Bool, +file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.plan(file, id, "sol_plans")
    process(A.Human{}, None{}, submit, db, file, id, port)
