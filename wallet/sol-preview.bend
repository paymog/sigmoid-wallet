import Base
import ../sol/policy.bend as Policy
import ./sol-net.bend as Net
import ./preview-binding.bend as P
import ./sol-budget.bend as Budget
import ./sol-pay.bend as Pay
import ./spl-pay.bend as Spl
import ./sol-sync.bend as S
import ./delta.bend as Delta
import ./core.bend as Core
import ./watch.bend as W
import ./rpc.bend as Rpc
import ./store.bend as Store
import ../input.bend as Input
import ../decoding.bend as D
import ../sol/asset.bend as Asset
import ../sol/build.bend as B
import ../sol/message.bend as M
import ../sol/shape.bend as H
import ../sol/token.bend as T
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as Json
import ./preview-store.bend as PreviewStore

type Payment is Data:
  Native{keys: B.Keys, rows: B.Rows, value: Int.U64}
  Token{source: String, dest: String, mint: String, owner: String, decimals: Nat, create: Bool, value: Int.U64}

def token_payment(t: T.Transfer, fields: H.Fields) -> Payment & H.Budget:
  T.Checked{_, source, dest, mint, owner, _, units, scale} = t
  H.Fields{_, _, _, c, b} = fields
  (Token{M.address(source), M.address(dest), M.address(mint), M.address(owner), scale, H.creates(c), M.amount.word(units)}, b)

def native_payment(accepted: Policy.Accepted) -> IO(Payment & H.Budget):
  match accepted:
    case Policy.Accepted{_, _, Policy.NativeLines{_, +rows, b}, _}:
      do IO<Payment & H.Budget>:
        total : Word(64n) <- Input.require(Word(64n), B.total(rows), "SOL total overflow")
        return (Native{B.recipients(rows), rows, Int.U64{total}}, b)
    case _: IO.die(Payment & H.Budget, 1, "Invalid SOL plan")

def payment(token: Bool, +msg: B.Bytes, +payer: B.Bytes) -> IO(Payment & H.Budget):
  match token:
    case True{}:
      do IO<Payment & H.Budget>:
        +fields : H.Fields <- Input.accepted(H.Fields, H.fields(msg, payer))
        t : T.Transfer <- Spl.reconstruct(fields, msg)
        return token_payment(t, fields)
    case False{}:
      do IO<Payment & H.Budget>:
        accepted : Policy.Accepted <- Input.accepted(Policy.Accepted, Policy.decide(Policy.Sol{}, "", msg, payer))
        native_payment(accepted)

def destinations(keys: B.Keys) -> List<&1, Json.Val>:
  match keys:
    case Nil{}: []
    case key <> rest: W.string(M.address(key)) <> destinations(rest)


def addresses(p: Payment, payer: String) -> Json.Val:
  match p:
    case Native{keys, _, _}: Json.Arr{W.string(payer) <> destinations(keys)}
    case Token{src, dest, _, _, _, _, _}: Json.Arr{[W.string(payer), W.string(src), W.string(dest)]}

def count(p: Payment) -> String:
  match p:
    case Native{keys, _, _}: Nat.show(1n+List.length(&2, B.Bytes, keys))
    case _: "3"

def amount(+s: String) -> Maybe<&2, Int.U64>:
  do Maybe<&2, Int.U64>:
    +v : Int.U64 <- Bool.pick(Unit -> Maybe<&2, Int.U64>, Nat.is_le(String.length(s), 20n), _ => Int.U64.read(s), _ => None{})(Unit{})
    Bool.pick(Maybe<&2, Int.U64>, String.eq(Int.U64.show(v), s), Some{v}, None{})

def result(r: Core.Reply) -> String:
  match r:
    case Done{v}: Rpc.json(v)
    case Fail{_}: "null"

def ask(node: Core.Node, method: String, params: List<&1, Json.Val>) -> IO(String):
  do IO<String>:
    r : Core.Reply <- Core.request(node, method, params, 10)
    return result(r)

def slot(db: U32, doc: String) -> IO(Maybe<&2, Int.U64>):
  do IO<Maybe<&2, Int.U64>>:
    text : String <- Store.scalar(db, "SELECT coalesce(?1->'$.context.slot','')", [doc])
    return P.slot(text)

def minimum(s: Maybe<&2, Int.U64>) -> Json.Val:
  match s:
    case Some{n}: Json.Num{Json.utf8(Int.U64.show(n))}
    case None{}: W.number(0n)

def accounts(node: Core.Node, payer: String, p: Payment, min: Maybe<&2, Int.U64>) -> IO(String):
  config : Json.Val = Json.Obj{[(Json.utf8("commitment"), W.string("finalized")), (Json.utf8("encoding"), W.string("base64")), (Json.utf8("minContextSlot"), minimum(min))]}
  ask(node, "getMultipleAccounts", [addresses(p, payer), config])

def report(id: String, max: String, status: String, reason: String, point: String, changes: String, missing: String) -> String:
  "{\"version\":1,\"plan\":" ++ Rpc.json(W.string(id)) ++ ",\"status\":\"" ++ status ++ "\",\"reason\":" ++ reason ++ ",\"point\":" ++ point ++ ",\"changes\":[" ++ changes ++ "],\"missing\":[" ++ missing ++ "],\"fee\":{\"max\":\"" ++ max ++ "\"}}"

def unavailable(id: String, max: String, reason: String) -> String:
  report(id, max, "unavailable", Rpc.json(W.string(reason)), "null", "", "")

type Rows is Data:
  Rows{changes: String, missing: String}

def prepend(row: String, +rest: String) -> String:
  row ++ Bool.pick(String, String.eq(rest, ""), "", ",") ++ rest

def observed(a: Maybe<&2, Int.U64>, b: Maybe<&2, Int.U64>, start: String, role: String, reason: String, changes: String, missing: String) -> Rows:
  match a b:
    case Some{+x} Some{+y}:
      diff = Delta.show(Delta.delta(256n, Budget.widen(x), Budget.widen(y)))
      text = start ++ ",\"role\":\"" ++ role ++ "\",\"before\":\"" ++ Int.U64.show(x) ++ "\",\"after\":\"" ++ Int.U64.show(y) ++ "\",\"delta\":\"" ++ diff ++ "\"}"
      Rows{prepend(text, changes), missing}
    case _ _:
      Rows{changes, prepend(start ++ ",\"reason\":\"" ++ reason ++ "\"}", missing)}

def row(a: Maybe<&2, Int.U64>, b: Maybe<&2, Int.U64>, account: String, asset: String, role: String, reason: String, rows: Rows) -> Rows:
  Rows{changes, missing} = rows
  start = "{\"account\":\"" ++ account ++ "\",\"asset\":" ++ asset
  observed(a, b, start, role, reason, changes, missing)


def sol() -> String:
  "{\"kind\":\"native\",\"id\":null,\"decimals\":9}"

def lamports(db: U32, list: String, index: String, absent: Bool) -> IO(Maybe<&2, Int.U64>):
  do IO<Maybe<&2, Int.U64>>:
    raw : String <- Store.scalar(db, "SELECT CASE WHEN a='null' THEN ?3 ELSE coalesce(a->'lamports','') END FROM (SELECT ?1->('$['||?2||']') a)", [list, index, Bool.pick(String, absent, "0", "")])
    return amount(raw)

def decode_token(missing: Bool, raw: String, mint: String, owner: String, absent: Bool) -> Maybe<&2, Int.U64>:
  match missing:
    case True{}: Bool.pick(Maybe<&2, Int.U64>, absent, amount("0"), None{})
    case False{}:
      do Maybe<&2, Int.U64>:
        +bytes : B.Bytes <- D.base64(raw)
        state : Nat <- List.get(&2, Nat, bytes, 108n)
        ok : Bool = Nat.is_eq(state, 1n) && String.eq(M.address(T.key(bytes, 0n)), mint) && String.eq(M.address(T.key(bytes, 32n)), owner)
        units : Int.U64 = M.amount.word(List.take(&2, Nat, List.drop(&2, Nat, bytes, 64n), 8n))
        Bool.pick(Maybe<&2, Int.U64>, ok, Some{units}, None{})

def tokens(db: U32, list: String, index: String, mint: String, owner: String, absent: Bool) -> IO(Maybe<&2, Int.U64>):
  do IO<Maybe<&2, Int.U64>>:
    +raw : String <- Store.scalar(db, "SELECT CASE WHEN a='null' THEN 'null' WHEN a->'owner'=json_quote(?3) AND a->'space'='165' AND json_array_length(a,'$.data')=2 AND a->>'$.data[1]'='base64' AND json_type(a,'$.data[0]')='text' AND length(a->'$.data[0]')=222 THEN a->>'$.data[0]' ELSE '' END FROM (SELECT ?1->('$['||?2||']') a)", [list, index, Asset.program()])
    return decode_token(String.eq(raw, "null"), raw, mint, owner, absent)

# Simulation reports a final balance per account, including all repeated transfers.
def credit(rows: B.Rows, +dest: B.Bytes) -> Int.U64:
  match rows:
    case Nil{}: Int.U64.from_u32(0)
    case M.Transfer{key, le} <> tail:
      amount = Bool.pick(Int.U64, M.same(key, dest), M.amount.word(le), Int.U64.from_u32(0))
      Int.U64.add(amount, credit(tail, dest))

def balances(keys: B.Keys, +rows: B.Rows, +index: Nat, +db: U32, +before: String, +after: String) -> IO(Rows):
  match keys:
    case Nil{}: IO.pure(Rows, Rows{"", ""})
    case +key <> tail:
      do IO<Rows>:
        +a : Maybe<&2, Int.U64> <- lamports(db, before, Nat.show(index), True{})
        b : Maybe<&2, Int.U64> <- lamports(db, after, Nat.show(index), False{})
        rest : Rows <- balances(tail, rows, 1n+index, db, before, after)
        return row(a, Net.transfer(a, b, credit(rows, key)), M.address(key), sol(), "recipient", "Could not verify the recipient balance.", rest)

def recipients(p: Payment, +db: U32, +payer: String, +before: String, +after: String) -> IO(Rows):
  match p:
    case Native{keys, rows, _}: balances(keys, rows, 1n, db, before, after)
    case Token{_, _, +mint, +owner, scale, create, +units}:
      +asset = "{\"kind\":\"token\",\"id\":\"" ++ mint ++ "\",\"decimals\":" ++ Nat.show(scale) ++ "}"
      do IO<Rows>:
        a : Maybe<&2, Int.U64> <- tokens(db, before, "1", mint, payer, False{})
        +b : Maybe<&2, Int.U64> <- tokens(db, after, "1", mint, payer, False{})
        +x : Maybe<&2, Int.U64> <- tokens(db, before, "2", mint, owner, create)
        y : Maybe<&2, Int.U64> <- tokens(db, after, "2", mint, owner, False{})
        dest : Rows = row(x, Net.transfer(x, y, units), owner, asset, "recipient", "Could not verify the destination token balance.", Rows{"", ""})
        return row(Net.transfer(b, a, units), b, payer, asset, "sender", "Could not verify the source token balance.", dest)

def rent(value: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  do Maybe<&2, Int.U64>:
    +n : Int.U64 <- value
    Bool.pick(Maybe<&2, Int.U64>, Cmp.is_le(Word.cmp(256n, Budget.widen(n), H.rent165())), Some{n}, None{})

def debit(p: Payment, +db: U32, before: String, after: String) -> IO(Maybe<&2, Int.U64>):
  match p:
    case Native{_, _, units}: IO.pure(Maybe<&2, Int.U64>, Some{units})
    case Token{_, _, _, _, _, True{}, _}:
      do IO<Maybe<&2, Int.U64>>:
        created : String <- Store.scalar(db, "SELECT CASE WHEN ?1->'$[2]'='null' THEN coalesce(?2->'$[2].lamports','') ELSE '0' END", [before, after])
        return rent(amount(created))
    case _: IO.pure(Maybe<&2, Int.U64>, amount("0"))

def complete(id: String, max: String, +at: String, rows: Rows) -> String:
  Rows{changes, +missing} = rows
  point = "{\"kind\":\"slot\",\"id\":\"" ++ at ++ "\",\"height\":\"" ++ at ++ "\"}"
  report(id, max, Bool.pick(String, String.eq(missing, ""), "complete", "partial"), "null", point, changes, missing)

def changes(+db: U32, id: String, +max: String, +payer: String, +p: Payment, at: String, +before: String, +after: String, fee: String) -> IO(String):
  do IO<String>:
    rest : Rows <- recipients(p, db, payer, before, after)
    +a : Maybe<&2, Int.U64> <- lamports(db, before, "0", False{})
    b : Maybe<&2, Int.U64> <- lamports(db, after, "0", False{})
    expected : Maybe<&2, Int.U64> <- debit(p, db, before, after)
    net : Maybe<&2, Int.U64> = Net.adjust(a, Net.refund(b, amount(fee), amount(max)), expected)
    return complete(id, max, at, row(a, net, payer, sol(), "sender", "Could not reconcile the payer balance and network fee.", rest))

def decide(expired: Bool, compatible: Bool, failed: Bool, ok: Bool, db: U32, id: String, max: String, payer: String, p: Payment, at: String, before: String, after: String, fee: String) -> IO(String):
  match expired compatible failed ok:
    case True{} _ _ _: IO.pure(String, unavailable(id, max, "The saved blockhash has expired or is invalid."))
    case _ False{} _ _: IO.pure(String, unavailable(id, max, "The node returned incompatible slots or the accounts changed."))
    case _ _ True{} _: IO.pure(String, report(id, max, "failed", "\"The payment failed in simulation.\"", "null", "", ""))
    case _ _ _ True{}: changes(db, id, max, payer, p, at, before, after, fee)
    case _ _ _ _: IO.pure(String, unavailable(id, max, "The node did not simulate the saved message with the requested accounts."))

def compatible(a: Maybe<&2, Int.U64>, b: Maybe<&2, Int.U64>, c: Maybe<&2, Int.U64>, d: Maybe<&2, Int.U64>, before: String, again: String) -> Bool:
  match a b c d:
    case Some{i} Some{+j} Some{+k} Some{l}: Int.U64.is_le(i, j) && Int.U64.is_le(j, k) && Int.U64.is_le(k, l) && String.eq(before, again)
    case _ _ _ _: False{}

def finish(height: Maybe<&2, Int.U64>, live: Int.U64 -> Bool, at: Maybe<&2, Int.U64>, status: String, ok: Bool, db: U32, id: String, max: String, payer: String, p: Payment, before: String, after: String, fee: String) -> IO(String):
  match height at:
    case Some{now} Some{s}:
      +result = Bool.pick(String, live(now), status, "expired")
      decide(String.eq(result, "expired"), ok, String.eq(result, "failed"), String.eq(result, "ok"),
        db, id, max, payer, p, Int.U64.show(s), before, after, fee)
    case _ _: IO.pure(String, unavailable(id, max, "The node did not return the block height and simulation slot."))

def preview(+db: U32, +node: Core.Node, id: String, max: String, +payer: String, +p: Payment, message: String, raw: String, live: Int.U64 -> Bool) -> IO(String):
  do IO<String>:
    height : String <- ask(node, "getBlockHeight", [S.finalized()])
    +first : String <- accounts(node, payer, p, None{})
    +a : Maybe<&2, Int.U64> <- slot(db, first)
    +quote : String <- ask(node, "getFeeForMessage", [W.string(message), Json.Obj{[(Json.utf8("commitment"), W.string("finalized")), (Json.utf8("minContextSlot"), minimum(a))]}])
    +b : Maybe<&2, Int.U64> <- slot(db, quote)
    requested : Json.Val = Json.Obj{[(Json.utf8("encoding"), W.string("base64")), (Json.utf8("addresses"), addresses(p, payer))]}
    options : Json.Val = Pay.simulation([(Json.utf8("minContextSlot"), minimum(b)), (Json.utf8("accounts"), requested)])
    +sim : String <- ask(node, "simulateTransaction", [W.string(raw), options])
    +c : Maybe<&2, Int.U64> <- slot(db, sim)
    +last : String <- accounts(node, payer, p, c)
    d : Maybe<&2, Int.U64> <- slot(db, last)
    +before : String <- Store.scalar(db, "SELECT coalesce(?1->'value','null')", [first])
    again : String <- Store.scalar(db, "SELECT coalesce(?1->'value','null')", [last])
    fee : String <- Store.scalar(db, "SELECT coalesce(?1->'value','')", [quote])
    after : String <- Store.scalar(db, "SELECT coalesce(?1->'$.value.accounts','null')", [sim])
    status : String <- Store.scalar(db, "SELECT CASE WHEN coalesce(v->'replacementBlockhash','null')!='null' THEN 'invalid' WHEN v->>'err'='BlockhashNotFound' THEN 'expired' WHEN json_type(v,'$.err') IN ('object','text') THEN 'failed' WHEN v->'err'='null' AND json_array_length(?2)=CAST(?3 AS INTEGER) AND json_array_length(v,'$.accounts')=CAST(?3 AS INTEGER) THEN 'ok' ELSE 'invalid' END FROM (SELECT ?1->'value' v)", [sim,before,count(p)])
    finish(amount(height), live, c, status, compatible(a,b,c,d,before,again), db, id, max, payer, p, before, after, fee)


def fee_max(fees: H.Fees) -> String:
  H.Fees{_, _, total} = fees
  Int.Int.show(256n, False{}, 10, total)

def run_plan(plan: Payment & H.Budget, db: U32, node: Core.Node, id: String, payer: String, message: String, raw: String, live: Int.U64 -> Bool) -> IO(String):
  (p, b) = plan
  do IO<String>:
    bill : H.Fees <- Input.require(H.Fees, H.fees(H.Existing{}, b), "Invalid saved fee")
    preview(db, node, id, fee_max(bill), payer, p, message, raw, live)

def run(file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.plan(file, id, "sol_plans")
    network : String <- Store.scalar(db, "SELECT network FROM sol_plans JOIN profiles USING(name,network) WHERE id=? AND payer=address AND chain='sol'", [id])
    +payer : String <- Store.scalar(db, "SELECT payer FROM sol_plans WHERE id=?", [id])
    +hash : String <- Store.scalar(db, "SELECT hash FROM sol_plans WHERE id=?", [id])
    +text : String <- Store.scalar(db, "SELECT expiry FROM sol_plans WHERE id=?", [id])
    Input.check(Bool.not(String.is_empty(text)), "Durable nonce plans do not support previews")
    expiry : Int.U64 <- S.amount(text)
    live : (Int.U64 -> Bool) = now => Int.U64.is_le(now, expiry)
    +saved : String <- Store.scalar(db, "SELECT message FROM sol_plans WHERE id=? AND length(message)<=1648", [id])
    +token : Bool = String.starts_with(saved, "spl:")
    +message : String = String.drop(saved, Bool.pick(Nat, token, 4n, 0n))
    +msg : B.Bytes <- Input.require(B.Bytes, D.base64(message), "Invalid saved message")
    +key : B.Bytes <- S.fixed(payer, 32n)
    _ : B.Bytes <- S.fixed(hash, 32n)
    Input.check(M.same(T.key(msg, 4n), key) && String.eq(M.recent_hash(msg), hash), "Invalid saved payer or blockhash")
    plan : Payment & H.Budget <- payment(token, msg, key)
    snapshot : PreviewStore.Snapshot <- PreviewStore.capture(db, id)
    node : Core.Node <- S.connect(network, port)
    output : String <- run_plan(plan, db, node, id, payer, message, D.base64_encode(B.unsigned(msg)), live)
    PreviewStore.save(db, snapshot, output)


