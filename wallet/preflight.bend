import Base
import ./approval.bend as A
import ./core.bend as Core
import ./watch.bend as Watch
import ./store.bend as Store
import ./payment.bend as Payment
import ./build.bend as Build
import ./psbt.bend as B
import ./public.bend as Public
import ./returned.bend as Returned
import ./sigcheck.bend as Sigcheck
import ../input.bend as Input
import ../decoding.bend as Decode
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as Json

def budget(+mode: A.Mode, saved: P.Psbt, tx: Tx.Tx, cap: String) -> IO(Unit):
  P.Psbt{_, inputs, _} = saved
  do IO<Unit>:
    prev : List<&2, Tx.TxOut> <- Sigcheck.prevouts(inputs)
    paid : Int.U64 <- A.require(Int.U64, mode, Intent.total(prev), "Invalid input total")
    sent : Int.U64 <- A.require(Int.U64, mode, Intent.total(Build.outputs(tx)), "Invalid output total")
    fee : Int.U64 <- A.require(Int.U64, mode, Intent.fee(paid, sent), "Invalid transaction fee")
    limit : Int.U64 <- A.require(Int.U64, mode, Payment.sats(cap), "Invalid fee limit")
    A.check(mode, Int.U64.is_le(fee, limit), "Fee exceeds saved limit")

def allowed(result: Json.Val) -> IO(Unit):
  match result:
    case Json.Arr{[entry]}:
      Watch.flag(Json.get(entry, "allowed"), True{}, "Mempool rejected transaction")
    case _:
      IO.die(Unit, 1, "Invalid mempool reply")

def hex(value: Maybe<&1, Json.Val>) -> IO(String):
  match value:
    case Some{v}:
      Watch.text(v)
    case None{}:
      IO.die(String, 1, "Incomplete signatures")

def finalize(+node: Core.Node, saved: Tx.Tx, signed: String) -> IO(String):
  do IO<String>:
    reply : Json.Val <- Watch.get(node, "finalizepsbt", [Watch.string(signed)])
    +raw : String <- hex(Json.get(reply, "hex"))
    bytes : List<&2, Nat> <- Input.require(List<&2, Nat>, Decode.hex(raw), "Invalid finalized bytes")
    +tx : Tx.Tx <- Input.require(Tx.Tx, Tx.parse(bytes), "Invalid finalized transaction")
    Input.check(B.matches(saved, tx), "Final transaction differs from approved payment")
    hash : List<&2, Nat> <- Public.txid(tx)
    decoded : Json.Val <- Watch.get(node, "decoderawtransaction", [Watch.string(raw)])
    Core.expect(Json.get(decoded, "txid"), Decode.hex_encode(List.reverse(&2, Nat, hash)))
    result : Json.Val <- Watch.get(node, "testmempoolaccept", [Json.Arr{[Watch.string(raw)]}])
    allowed(result)
    return raw

def policy(+mode: A.Mode, +saved: P.Psbt, +returned: P.Psbt) -> IO(Unit):
  do IO<Unit>:
    A.check(mode, Returned.accept(saved, returned), "Incomplete signatures, or a key or sighash type outside the saved plan")
    Sigcheck.verify(mode, saved, returned)

# Checks a returned PSBT and its signatures against the saved plan without a node.
def imported(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    +signed : String <- Input.stdin()
    +psbt : P.Psbt <- Input.require(P.Psbt, P.parse.base64(signed), "Invalid signed PSBT")
    Input.check(P.v0.only(psbt), "Expected PSBT v0")
    +db : U32 <- Store.plan(file, id, "plans")
    text : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    Store.finish(db)
    +saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(text), "Invalid saved PSBT")
    Input.check(Returned.agree(P.tx(saved), P.tx(psbt)), "Returned transaction differs from approved payment")
    policy(A.Human{}, saved, psbt)
    IO.print_err("Signatures verify against plan " ++ id ++ ". Run preflight for the node checks.")
    IO.print(signed)

def parse(+mode: A.Mode, signed: String) -> IO(P.Psbt & Tx.Tx):
  do IO<P.Psbt & Tx.Tx>:
    +psbt : P.Psbt <- A.require(P.Psbt, mode, P.parse.base64(signed), "Invalid signed PSBT")
    A.check(mode, P.v0.only(psbt), "Expected PSBT v0")
    actual : Tx.Tx <- A.require(Tx.Tx, mode, P.tx(psbt), "Missing returned transaction")
    return (psbt, actual)

def validate(+mode: A.Mode, +db: U32, +id: String, network: String, parsed: P.Psbt & Tx.Tx) -> IO(Tx.Tx):
  (psbt, actual) = parsed
  do IO<Tx.Tx>:
    state : String = Bool.pick(String, String.is_empty(A.command(mode)), "state='prepared'", "state IN ('prepared','attempting')")
    text : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND network=? AND " ++ state, [id, network])
    cap : String <- Store.scalar(db, "SELECT cap FROM plans WHERE id=?", [id])
    +saved : P.Psbt <- A.require(P.Psbt, mode, P.parse.base64(text), "Invalid saved PSBT")
    +expected : Tx.Tx <- A.require(Tx.Tx, mode, P.tx(saved), "Missing saved transaction")
    A.check(mode, B.matches(expected, actual), "Returned transaction differs from approved payment")
    policy(mode, saved, psbt)
    budget(mode, saved, expected, cap)
    return expected

def prepare(+db: U32, id: String, node: Core.Node, expected: Tx.Tx, signed: String) -> IO(String):
  do IO<String>:
    +raw : String <- finalize(node, expected, signed)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS checked(plan TEXT PRIMARY KEY,raw TEXT NOT NULL)", [])
    Store.execute(db, "INSERT INTO checked VALUES(?,?) ON CONFLICT(plan) DO UPDATE SET raw=excluded.raw", [id, raw])
    return raw

def run(file: String, +id: String, +network: String, port: String, cookie: String) -> IO(Unit):
  do IO<Unit>:
    +signed : String <- Input.stdin()
    parsed : P.Psbt & Tx.Tx <- parse(A.Human{}, signed)
    node : Core.Node <- Core.connect(network, port, cookie)
    +db : U32 <- Store.plan(file, id, "plans")
    expected : Tx.Tx <- validate(A.Human{}, db, id, network, parsed)
    raw : String <- prepare(db, id, node, expected, signed)
    Store.finish(db)
    IO.print(raw)
