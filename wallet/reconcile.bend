import Base
import ./batch.bend as B
import ./identity.bend as Identity
import ./plan.bend as Plan
import ./result.bend as R
import ./payment.bend as Payment
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as I
import ../decoding.bend as Decode
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def require(-A: Data, value: Maybe<&2, A>, reason: String) -> IO(A):
  match value:
    case Some{x}: IO.pure(A, x)
    case None{}: R.fail(A, "reconcile", "storage", reason)

def rows(result: B.Parsed) -> IO(B.Rows):
  match result:
    case Done{xs}: IO.pure(B.Rows, xs)
    case Fail{error}: R.fail(B.Rows, "reconcile", "storage", error)

def render(xs: B.Rows, +index: Nat, sep: String) -> String:
  match xs:
    case Nil{}: ""
    case B.Row{n, address, label, Tx.TxOut{value, _}} <> tail:
      sep ++ "{\"row\":" ++ R.quote(Nat.show(n)) ++ ",\"reference\":" ++ R.quote(label) ++ ",\"address\":" ++ R.quote(address) ++
        ",\"sats\":" ++ R.quote(Int.U64.show(I.amount(value))) ++ ",\"output_index\":" ++ R.quote(Nat.show(index)) ++ "}" ++ render(tail, 1n+index, ",")

def inputs(maps: List<&2, List<&2, P.Entry>>) -> Maybe<&2, List<&2, Tx.TxOut>>:
  match maps:
    case Nil{}: Some{[]}
    case m <> rest: Payment.cons(P.in.witness_utxo(m), inputs(rest))

def fee(psbt: P.Psbt, tx: Tx.Tx) -> Maybe<&2, Int.U64>:
  P.Psbt{_, maps, _} = psbt
  Tx.Tx{_, _, outs, _} = tx
  do Maybe<&2, Int.U64>:
    prev : List<&2, Tx.TxOut> <- inputs(maps)
    paid : Int.U64 <- I.total(prev)
    sent : Int.U64 <- I.total(outs)
    I.fee(paid, sent)

def show(+db: U32, +id: String, saved: Plan.Saved) -> IO(String):
  Plan.Saved{family, _, state, Identity.Plan{_, +network, _, _, encoded}, _, _, _} = saved
  do IO<String>:
    R.require(String.eq(family, "bitcoin"), "reconcile", "unsupported", "Expected a Bitcoin plan")
    csv : String <- R.scalar(db, "reconcile", "SELECT csv FROM batches WHERE plan=? AND length(CAST(csv AS BLOB))<=24576", [id])
    +items : B.Rows <- rows(B.parse(csv, network))
    extra : String <- R.scalar(db, "reconcile", "SELECT change_hex FROM batches WHERE plan=?", [id])
    change : B.Bytes <- require(B.Bytes, Decode.hex(extra), "Invalid saved change")
    +psbt : P.Psbt <- require(P.Psbt, P.parse.base64(encoded), "Invalid saved PSBT")
    +tx : Tx.Tx <- require(Tx.Tx, P.tx(psbt), "Invalid unsigned transaction")
    R.require(B.matches(items, change, tx), "reconcile", "storage", "Batch and PSBT outputs differ")
    total : Int.U64 <- require(Int.U64, I.total(B.outputs(items)), "Invalid total")
    +cost : Int.U64 <- require(Int.U64, fee(psbt, tx), "Invalid fee")
    +cap : String <- R.scalar(db, "reconcile", "SELECT cap FROM plans WHERE id=?", [id])
    limit : Int.U64 <- require(Int.U64, Payment.sats(cap), "Invalid fee cap")
    R.require(Int.U64.is_le(cost, limit), "reconcile", "storage", "Fee above cap")
    return "{\"name\":" ++ R.quote(id) ++ ",\"network\":" ++ R.quote(network) ++ Plan.facts(state) ++ ",\"total\":" ++ R.quote(Int.U64.show(total)) ++
      ",\"fee\":" ++ R.quote(Int.U64.show(cost)) ++ ",\"cap\":" ++ R.quote(cap) ++ ",\"rows\":[" ++ render(items, 0n, "") ++ "]}"

def read(+db: U32, +id: String) -> IO(String):
  do IO<String>:
    saved : Plan.Saved <- Plan.load(db, "reconcile", id)
    exists : Bool <- R.present(~(handle => cmd => sql => args => R.scalar(handle, cmd, sql, args)), db, "reconcile", "batches", "plan=?", [id])
    R.require(exists, "reconcile", "not_found", "No batch for this plan")
    show(db, id, saved)

def run(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    R.require(R.public(id, 64n), "reconcile", "usage", "Invalid plan name")
    +db : U32 <- R.open(file, "reconcile")
    result : String <- read(db, id)
    R.sql(Unit, "reconcile", SQL.db.close(db))
    IO.print(R.encode(R.Success{"reconcile", result}))
