import Base
import ./replacement.bend as R
import ./payment.bend as Payment
import ./store.bend as Store
import ./core.bend as Core
import ./watch.bend as Watch
import ./quote.bend as Quote
import ./preflight.bend as Preflight
import ./profile.bend as Profile
import ./multifund.bend as MF
import ./returned.bend as Returned
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as Intent
import ../input.bend as Input
import ../decoding.bend as Decode
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as Json

def amount(text: String) -> IO(Tx.Sats):
  do IO<Tx.Sats>:
    n : Int.U64 <- Input.require(Int.U64, Payment.sats(text), "Invalid satoshi amount")
    return Payment.halves(n)

def fee(paid: Tx.Sats, outputs: List<&2, Tx.TxOut>) -> IO(Tx.Sats):
  do IO<Tx.Sats>:
    total : Int.U64 <- Input.require(Int.U64, Intent.total(outputs), "Invalid output sum")
    value : Int.U64 <- Input.require(Int.U64, Intent.fee(Intent.amount(paid), total), "Invalid fee")
    return Payment.halves(value)

def last(xs: List<&2, Tx.TxOut>) -> IO(Tx.TxOut):
  match xs:
    case Con{out, _}:
      IO.pure(Tx.TxOut, out)
    case Nil{}:
      IO.die(Tx.TxOut, 1, "No change output")

def make(out: Tx.TxOut, inputs: List<&2, Tx.TxIn>, recipients: List<&2, Tx.TxOut>, paid: Tx.Sats, old: Tx.Sats, next: Tx.Sats, cap: Tx.Sats) -> IO(Tx.Tx):
  Tx.TxOut{value, +script} = out
  tap = Nat.is_eq(Tx.len(script), 34n)
  Input.require(Tx.Tx, R.bump(R.Original{inputs, recipients, script, value, old}, paid, next, cap, tap), "Nonreplaceable payment, fee outside limits or insufficient change")

def scripted(script: Maybe<&2, List<&2, Nat>>, +count: Nat, +outs: List<&2, Tx.TxOut>) -> Nat:
  match script:
    case None{}:
      Payment.weight(count, 0n, outs)
    case Some{+s}:
      MF.weight(count, Returned.threshold(s), Tx.len(s), outs)

# A multisig plan carries its witness script in each input map.
def units(maps: List<&2, List<&2, P.Entry>>, +count: Nat, +outs: List<&2, Tx.TxOut>) -> Nat:
  match maps:
    case Nil{}:
      Payment.weight(count, 0n, outs)
    case Con{m, _}:
      scripted(P.get(m, [5n]), count, outs)

def build(saved: P.Psbt, tx: Tx.Tx, intent: String, +next: Tx.Sats, +cap: Tx.Sats, increment: Nat) -> IO(String):
  P.Psbt{_, +maps, metadata} = saved
  Tx.Tx{_, +ins, +outs, _} = tx
  +count = Nat.sub(List.length(&2, Tx.TxOut, outs), 1n)
  +recipients = List.take(&2, Tx.TxOut, outs, count)
  +units = units(maps, List.length(&2, Tx.TxIn, ins), outs)
  do IO<String>:
    Input.check(String.eq(Decode.hex_encode(Tx.outs(recipients)), intent), "No wallet change or recipient mismatch")
    change : Tx.TxOut <- last(List.drop(&2, Tx.TxOut, outs, count))
    prev : List<&2, Tx.TxOut> <- Preflight.prevouts(maps)
    sum : Int.U64 <- Input.require(Int.U64, Intent.total(prev), "Invalid funding amount")
    +paid : Tx.Sats = Payment.halves(sum)
    +old : Tx.Sats <- fee(paid, outs)
    Input.check(Int.U64.is_le(Int.U64.add(Intent.amount(old), Payment.cost(increment, units)), Intent.amount(next)), "Fee increase below relay minimum")
    updated : Tx.Tx <- make(change, ins, recipients, paid, old, next, cap)
    return P.serialize.base64(P.Psbt{[P.Entry{[0n], Tx.serialize.legacy(updated)}], maps, metadata})

def run(args: List<String>, file: String, +parent: String, +network: String, port: String, cookie: String) -> IO(Unit):
  match args:
    case [+id, target, +limit]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid replacement ID")
        next : Tx.Sats <- amount(target)
        cap : Tx.Sats <- amount(limit)
        +node : Core.Node <- Core.connect(network, port, cookie)
        +db : U32 <- Store.open(file)
        txid : String <- Store.scalar(db, "SELECT txid FROM plans JOIN submissions ON plan=id WHERE id=? AND network=? AND state='submitted'", [parent, network])
        _ : Json.Val <- Watch.get(node, "getmempoolentry", [Watch.string(txid)])
        policy : Json.Val <- Watch.get(node, "getmempoolinfo", [])
        increment : Nat <- Quote.estimate(Json.get(policy, "incrementalrelayfee"))
        text : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=?", [parent])
        intent : String <- Store.scalar(db, "SELECT recipients FROM plans WHERE id=?", [parent])
        +saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(text), "Invalid original PSBT")
        tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(saved), "Missing original transaction")
        +encoded : String <- build(saved, tx, intent, next, cap, increment)
        Store.execute(db, "CREATE TABLE IF NOT EXISTS replacements(parent TEXT,child TEXT PRIMARY KEY)", [])
        active : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM replacements JOIN plans ON id=child WHERE parent=? AND state<>'abandoned'", [parent])
        Input.check(String.eq(active, "0"), "Replacement already exists")
        Store.execute(db, "INSERT INTO plans(id,name,network,tip,recipients,rate,cap,psbt) SELECT ?,name,network,tip,recipients,rate,?,? FROM plans WHERE id=?", [id, limit, encoded, parent])
        Store.execute(db, "INSERT INTO replacements VALUES(?,?)", [parent, id])
        Store.finish(db)
        IO.print(encoded)
    case _:
      IO.die(Unit, 2, "Expected NEW_PLAN NEW_FEE_SAT CAP_SAT")
