import Base
import ./core.bend as Core
import ./watch.bend as Watch
import ./store.bend as Store
import ./payment.bend as Payment
import ./build.bend as Build
import ./psbt.bend as B
import ./public.bend as Public
import ./returned.bend as Returned
import ../input.bend as Input
import ../decoding.bend as Decode
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as Json

def prevouts(xs: List<&2, List<&2, P.Entry>>) -> IO(List<&2, Tx.TxOut>):
  match xs:
    case Nil{}:
      IO.pure(List<&2, Tx.TxOut>, [])
    case Con{head, rest}:
      do IO<List<&2, Tx.TxOut>>:
        output : Tx.TxOut <- Input.require(Tx.TxOut, P.in.witness_utxo(head), "Missing saved input value")
        tail : List<&2, Tx.TxOut> <- prevouts(rest)
        return output <> tail

def budget(saved: P.Psbt, tx: Tx.Tx, cap: String) -> IO(Unit):
  P.Psbt{_, inputs, _} = saved
  do IO<Unit>:
    prev : List<&2, Tx.TxOut> <- prevouts(inputs)
    paid : Int.U64 <- Input.require(Int.U64, Intent.total(prev), "Invalid input total")
    sent : Int.U64 <- Input.require(Int.U64, Intent.total(Build.outputs(tx)), "Invalid output total")
    fee : Int.U64 <- Input.require(Int.U64, Intent.fee(paid, sent), "Invalid transaction fee")
    limit : Int.U64 <- Input.require(Int.U64, Payment.sats(cap), "Invalid fee limit")
    Input.check(Int.U64.is_le(fee, limit), "Fee exceeds saved limit")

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

def policy(saved: P.Psbt, returned: P.Psbt) -> IO(Unit):
  Input.check(Returned.accept(saved, returned), "Incomplete signatures, or a key or sighash type outside the saved plan")

# Checks a returned PSBT against the saved plan without a node. It does not verify the signatures.
def imported(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    +signed : String <- Input.stdin()
    +psbt : P.Psbt <- Input.require(P.Psbt, P.parse.base64(signed), "Invalid signed PSBT")
    Input.check(P.v0.only(psbt), "Expected PSBT v0")
    +db : U32 <- Store.open(file)
    text : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    Store.finish(db)
    +saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(text), "Invalid saved PSBT")
    Input.check(Returned.agree(P.tx(saved), P.tx(psbt)), "Returned transaction differs from approved payment")
    policy(saved, psbt)
    IO.print_err("Keys and sighash types match plan " ++ id ++ ". Run preflight to verify the signatures.")
    IO.print(signed)

def run(file: String, +id: String, +network: String, port: String, cookie: String) -> IO(Unit):
  do IO<Unit>:
    +signed : String <- Input.stdin()
    +psbt : P.Psbt <- Input.require(P.Psbt, P.parse.base64(signed), "Invalid signed PSBT")
    Input.check(P.v0.only(psbt), "Expected PSBT v0")
    actual : Tx.Tx <- Input.require(Tx.Tx, P.tx(psbt), "Missing returned transaction")
    node : Core.Node <- Core.connect(network, port, cookie)
    +db : U32 <- Store.open(file)
    text : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND network=? AND state='prepared'", [id, network])
    cap : String <- Store.scalar(db, "SELECT cap FROM plans WHERE id=?", [id])
    +saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(text), "Invalid saved PSBT")
    +expected : Tx.Tx <- Input.require(Tx.Tx, P.tx(saved), "Missing saved transaction")
    Input.check(B.matches(expected, actual), "Returned transaction differs from approved payment")
    policy(saved, psbt)
    budget(saved, expected, cap)
    +raw : String <- finalize(node, expected, signed)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS checked(plan TEXT PRIMARY KEY,raw TEXT NOT NULL)", [])
    Store.execute(db, "INSERT INTO checked VALUES(?,?) ON CONFLICT(plan) DO UPDATE SET raw=excluded.raw", [id, raw])
    Store.finish(db)
    IO.print(raw)
