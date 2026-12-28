import Base
import ../sol/address.bend as Address
import ../sol/build.bend as Sol
import ../sol/policy.bend as S
import ../sol/shape.bend as H
import ../sol/message.bend as M
import ./batch.bend as B
import ./evm-reconcile.bend as Evm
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

def detail(sol: Bool, value: String, index: String, state: String) -> String:
  match sol:
    case False{}: ",\"sats\":" ++ R.quote(value) ++ ",\"output_index\":" ++ R.quote(index)
    case True{}: ",\"lamports\":" ++ R.quote(value) ++ ",\"instruction_index\":" ++ R.quote(index) ++ ",\"state\":" ++ R.quote(state)

def render(xs: B.Rows, +index: Nat, sep: String, +sol: Bool, +state: String) -> String:
  match xs:
    case Nil{}: ""
    case B.Row{n, address, label, value, _} <> tail:
      sep ++ "{\"row\":" ++ R.quote(Nat.show(n)) ++ ",\"reference\":" ++ R.quote(label) ++ ",\"address\":" ++ R.quote(address) ++
        detail(sol, Int.U64.show(value), Nat.show(index), state) ++ "}" ++ render(tail, 1n+index, ",", sol, state)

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

def report(id: String, network: String, state: String, total: Int.U64, fee: String, cap: String, rows: String) -> String:
  "{\"name\":" ++ R.quote(id) ++ ",\"network\":" ++ R.quote(network) ++ Plan.facts(state) ++ ",\"total\":" ++ R.quote(Int.U64.show(total)) ++
    ",\"fee\":" ++ R.quote(fee) ++ ",\"cap\":" ++ R.quote(cap) ++ ",\"rows\":[" ++ rows ++ "]}"

def bitcoin(+db: U32, +id: String, saved: Plan.Saved, csv: String) -> IO(String):
  Plan.Saved{family, _, state, Identity.Plan{_, +network, _, _, encoded}, _, _, _} = saved
  do IO<String>:
    R.require(String.eq(family, "bitcoin"), "reconcile", "unsupported", "Expected a Bitcoin plan")
    +items : B.Rows <- rows(B.parse(csv, B.Bitcoin{}, network))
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
    return report(id, network, state, total, Int.U64.show(cost), cap, render(items, 0n, "", False{}, ""))

def packet(result: Result<&2, &2, String, S.Input>) -> IO(Sol.Bytes):
  match result:
    case Done{S.Packet{False{}, msg}}: IO.pure(Sol.Bytes, msg)
    case _: R.fail(Sol.Bytes, "reconcile", "storage", "Invalid saved SOL transaction")

def budget(result: S.Decision, +rows: Sol.Rows) -> IO(H.Budget):
  match result:
    case Done{S.Accepted{_, _, S.NativeLines{_, actual, b}, _}}:
      do IO<H.Budget>:
        R.require(S.same_rows(actual, rows), "reconcile", "storage", "Batch and SOL transfers differ")
        return b
    case _: R.fail(H.Budget, "reconcile", "storage", "Invalid SOL message")

def cost(fees: H.Fees) -> String:
  H.Fees{_, _, total} = fees
  Int.Int.show(256n, False{}, 10, total)

def receipt(db: U32, +id: String, network: String, +state: String, items: B.Rows, total: Word(64n), +b: H.Budget) -> IO(String):
  index = H.count(b)
  render_report : String -> String -> String = fee => cap =>
    report(id, network, state, Int.U64{total}, fee, cap, render(items, index, "", True{}, state))
  do IO<String>:
    bill : H.Fees <- require(H.Fees, H.fees(H.Existing{}, b), "Invalid fee")
    +fee : String = cost(bill)
    +cap : String <- R.scalar(db, "reconcile", "SELECT fee_cap FROM sol_plans WHERE id=?", [id])
    +limit : Int.U64 <- require(Int.U64, Int.U64.read(cap), "Invalid fee cap")
    charged : Int.U64 <- require(Int.U64, Int.U64.read(fee), "Fee overflow")
    R.require(String.eq(cap, Int.U64.show(limit)) && Int.U64.is_le(charged, limit), "reconcile", "storage", "Invalid or exceeded fee cap")
    return render_report(fee, cap)

def solana(+db: U32, +id: String, +network: String, +state: String, payer: String, hash: String, encoded: String, csv: String) -> IO(String):
  do IO<String>:
    +items : B.Rows <- rows(B.parse(csv, B.Solana{}, network))
    +xs : Sol.Rows = B.transfers(items)
    +msg : Sol.Bytes <- packet(S.packet(encoded))
    key : Sol.Bytes <- require(Sol.Bytes, Address.decode(payer), "Invalid SOL payer")
    R.require(String.eq(M.recent_hash(msg), hash), "reconcile", "storage", "Blockhash differs from plan")
    +b : H.Budget <- budget(S.decide(S.Sol{}, "sol:" ++ network, msg, key), xs)
    total : Word(64n) <- require(Word(64n), Sol.total(xs), "Invalid total")
    receipt(db, id, network, state, items, total, b)

def show(+db: U32, +id: String, +saved: Plan.Saved, +csv: String) -> IO(String):
  Plan.Saved{family, _, state, Identity.Plan{_, network, payer, _, encoded}, _, hash, _} = saved
  Bool.pick(Unit -> IO(String), String.eq(family, "solana"),
    _ => solana(db, id, network, state, payer, hash, encoded, csv), _ => bitcoin(db, id, saved, csv))(Unit{})

def single(+db: U32, +id: String, csv: String) -> IO(String):
  do IO<String>:
    saved : Plan.Saved <- Plan.load(db, "reconcile", id)
    show(db, id, saved, csv)

def read(+db: U32, +id: String) -> IO(String):
  do IO<String>:
    exists : Bool <- R.present(~(handle => cmd => sql => args => R.scalar(handle, cmd, sql, args)), db, "reconcile", "batches", "plan=?", [id])
    R.require(exists, "reconcile", "not_found", "No batch for this plan")
    +csv : String <- R.scalar(db, "reconcile", "SELECT csv FROM batches WHERE plan=? AND length(CAST(csv AS BLOB))<=24576", [id])
    evm : Bool <- R.present(~(handle => cmd => sql => args => R.scalar(handle, cmd, sql, args)), db, "reconcile", "evm_batches", "id=?", [id])
    Bool.pick(Unit -> IO(String), evm, _ => Evm.read(db, id, csv), _ => single(db, id, csv))(Unit{})

def run(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    R.require(R.public(id, 64n), "reconcile", "usage", "Invalid plan name")
    +db : U32 <- R.open(file, "reconcile")
    result : String <- read(db, id)
    R.sql(Unit, "reconcile", SQL.db.close(db))
    IO.print(R.encode(R.Success{"reconcile", result}))
