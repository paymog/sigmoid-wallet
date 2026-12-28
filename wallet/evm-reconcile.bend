import Base
import ./batch.bend as C
import ./evm-domain.bend as Domain
import ./evm-batch.bend as M
import ./evm-budget.bend as Budget
import ./plan.bend as Plan
import ./result.bend as R
import ../amount.bend as Amount
import ../amount-word.bend as A
import ../decoding.bend as D
import ../evm/intent.bend as I
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def require(-T: Data, x: Maybe<&2, T>) -> IO(T):
  match x:
    case Some{v}: IO.pure(T, v)
    case None{}: R.fail(T, "reconcile", "storage", "Invalid EVM batch data")

def accepted(-T: Data, x: I.Parse(T)) -> IO(T):
  match x:
    case Done{v}: IO.pure(T, v)
    case Fail{why}: R.fail(T, "reconcile", "storage", why)

def check(ok: Bool) -> IO(Unit):
  R.require(ok, "reconcile", "storage", "Batch and EVM payment differ")

def query(+db: U32, sql: String, args: C.Lines, count: Nat) -> IO(C.Lines):
  do IO<C.Lines>:
    +stmt : U32 <- R.sql(U32, "reconcile", SQL.stmt.prepare(db, sql))
    R.bind(args, "reconcile", stmt, 1)
    found : Bool <- R.sql(Bool, "reconcile", SQL.stmt.step(stmt))
    check(found)
    row : C.Lines <- Plan.columns(count, stmt, 0)
    more : Bool <- R.sql(Bool, "reconcile", SQL.stmt.step(stmt))
    R.sql(Unit, "reconcile", SQL.stmt.finalize(stmt))
    check(Bool.not(more))
    return row

def extract(plan: I.Plan) -> I.Transfer:
  I.Plan{_, _, _, tx} = plan
  tx

def transfer(+raw: String, net: I.Network) -> IO(I.Transfer):
  do IO<I.Transfer>:
    check(String.starts_with(raw, "0x") && Nat.is_le(String.length(raw), 354n))
    payload : I.Octets <- require(I.Octets, D.hex(String.drop(raw, 2n)))
    plan : I.Plan <- accepted(I.Plan, I.prepare(payload, net))
    return extract(plan)

type Batch is Data:
  Batch{id: String, net: I.Network, tip: String, price: I.Octets, sender: String, sql: String}

def original(tx: I.Transfer, batch: Batch, expected: String, amount: I.Octets, address: I.Octets, cap: String) -> IO(Nat):
  I.Transfer{_, nonce, tip, +price, gas, to, value} = tx
  Batch{_, _, priority, maximum, _, _} = batch
  do IO<Nat>:
    check(String.eq(Amount.decimal(nonce), expected) && String.eq(D.hex_encode(tip), priority) && I.equal_bytes(price, maximum) && I.equal_bytes(to, address) && I.equal_bytes(value, amount))
    +units : Nat <- require(Nat, Budget.gas_limit(21000n, gas))
    check(String.eq(Budget.max_fee(units, price), cap))
    return units

def related(tx: I.Transfer, cancel: Bool, expected: String, sender: String, address: I.Octets, amount: I.Octets) -> IO(Unit):
  I.Transfer{_, nonce, _, _, _, +to, +value} = tx
  valid = Bool.pick(Bool, cancel, String.eq("0x" ++ D.hex_encode(to), sender) && I.equal_bytes(value, []), I.equal_bytes(to, address) && I.equal_bytes(value, amount))
  check(String.eq(Amount.decimal(nonce), expected) && valid)

type Total is Data:
  Total{confirmed: Word(288n), pending: Word(288n), failed: Word(288n), gas: Nat, rows: String}

def add(total: Total, +paid: Bool, +failed: Bool, amount: I.Octets, gas: Nat, row: String) -> Total:
  Total{+a, +b, +c, g, tail} = total
  +v = A.from_le(36n, List.reverse(&2, Nat, amount))
  x = Bool.pick(Word(288n), paid, Word.add(288n, a, v), a)
  y = Bool.pick(Word(288n), paid || failed, b, Word.add(288n, b, v))
  z = Bool.pick(Word(288n), failed, Word.add(288n, c, v), c)
  Total{x, y, z, Nat.add(gas, g), row ++ tail}

def record(fields: C.Lines, +batch: Batch, row: M.Row, +plan: String, +nonce: String, finish: @+paid:Bool -> @+failed:Bool -> I.Octets -> Nat -> String -> Total, sep: String) -> IO(Total):
  match fields:
    case [raw, cap, +active, +kind, +state, attempt]:
      Batch{_, +net, _, _, sender, _} = batch
      C.Row{n, address, label, +amount, +to} = row
      +cancel = String.eq(kind, "cancellation")
      +success = String.starts_with(state, "confirmed at ")
      +cancelled = cancel && success
      status = Bool.pick(String, cancelled, "cancelled", state)
      do IO<Total>:
        tx : I.Transfer <- transfer(raw, net)
        gas : Nat <- original(tx, batch, nonce, amount, to, cap)
        _ : Unit <- Bool.pick(Unit -> IO(Unit), String.eq(active, plan), _ => IO.pure(Unit, Unit{}), _ => do IO<Unit>:
          replacement : I.Transfer <- transfer(attempt, net)
          related(replacement, cancel, nonce, sender, to, amount))(Unit{})
        item : String = sep ++ "{\"row\":" ++ R.quote(Nat.show(n)) ++ ",\"reference\":" ++ R.quote(label) ++ ",\"address\":" ++ R.quote(address) ++ ",\"wei\":" ++ R.quote(Amount.decimal(amount)) ++ ",\"plan\":" ++ R.quote(plan) ++ ",\"nonce\":" ++ R.quote(nonce) ++ ",\"active_plan\":" ++ R.quote(active) ++ ",\"kind\":" ++ R.quote(kind) ++ ",\"state\":" ++ R.quote(status) ++ "}"
        return finish(success && Bool.not(cancel), cancelled || String.starts_with(state, "failed at "), amount, gas, item)
    case _: R.fail(Total, "reconcile", "storage", "Incomplete EVM payment")

def collect(xs: M.Items, +batch: Batch, +db: U32, sep: String) -> IO(Total):
  match xs:
    case Nil{}: IO.pure(Total, Total{Word.zero(288n), Word.zero(288n), Word.zero(288n), 0n, ""})
    case M.Item{+row, seq} <> rest:
      C.Row{n, _, _, _, _} = row
      Batch{+id, _, _, _, _, sql} = batch
      +plan = M.name(id, n)
      +nonce = Int.U64.show(seq)
      do IO<Total>:
        fields : C.Lines <- query(db, sql, [id, plan, nonce], 6n)
        tail : Total <- collect(rest, batch, db, ",")
        record(fields, batch, row, plan, nonce, add(tail), sep)

def show(value: Word(288n)) -> String: R.quote(Int.Int.show(288n, False{}, 10, value))

def amounts(+a: Word(288n), +b: Word(288n), +c: Word(288n), fees: String) -> String:
  sum = Word.add(288n, a, Word.add(288n, b, c))
  ",\"unit\":\"wei\",\"atomic\":false,\"requested\":" ++ show(sum) ++ ",\"confirmed\":" ++ show(a) ++ ",\"pending\":" ++ show(b) ++ ",\"failed\":" ++ show(c) ++ fees

def report(total: Total, id: String, network: String, price: I.Octets, +cap: String, base: Bool) -> IO(String):
  Total{a, b, c, g, rows} = total
  values = amounts(a, b, c)
  +fee = Budget.max_fee(g, price)
  do IO<String>:
    +limit : Word(256n) <- require(Word(256n), Int.Int.read(256n, False{}, 10, cap))
    cost : Word(256n) <- require(Word(256n), Int.Int.read(256n, False{}, 10, fee))
    check(String.eq(cap, Int.Int.show(256n, False{}, 10, limit)) && Cmp.is_le(Word.cmp(256n, cost, limit)))
    fees : String = Bool.pick(String,base,",\"executionMaxWei\":" ++ R.quote(fee) ++ ",\"executionBudgetWei\":",",\"fee\":" ++ R.quote(fee) ++ ",\"cap\":")
    return "{\"name\":" ++ R.quote(id) ++ ",\"network\":" ++ R.quote(network) ++ values(fees) ++ R.quote(cap) ++ ",\"rows\":[" ++ rows ++ "]}"

def item_sql(attempts: Bool) -> String:
  state = Bool.pick(String, attempts, "CASE WHEN e.state='prepared' AND EXISTS(SELECT 1 FROM evm_attempts WHERE plan=e.id) THEN 'attempting' ELSE e.state END", "e.state")
  "SELECT p.raw,p.fee_cap,e.id,e.kind," ++ state ++ ",e.raw FROM evm_batches b JOIN evm_plans p USING(name,sender,chain_id,genesis) JOIN evm_plans e ON e.original=p.id AND e.sender=p.sender AND e.chain_id=p.chain_id AND e.genesis=p.genesis AND e.nonce=p.nonce " ++
    "WHERE b.id=?1 AND p.id=?2 AND p.original=p.id AND p.kind='original' AND p.nonce=?3 ORDER BY (e.state GLOB 'confirmed at *' OR e.state GLOB 'failed at *') DESC,e.rowid DESC LIMIT 1"

def decode(fields: C.Lines, db: U32, +id: String, csv: String, sql: String) -> IO(String):
  match fields:
    case [chain, network_name, chain_id, sender, start, count, tip, maximum, cap]:
      do IO<String>:
        +net : I.Network <- require(I.Network, I.lookup(chain))
        R.require(String.eq(Domain.quantity(I.chain(net)), chain_id), "reconcile", "storage", "Invalid chain ID")
        +rows : M.Rows <- accepted(M.Rows, M.parse(C.lines(csv)))
        check(String.eq(count, Nat.show(List.length(&2, M.Row, rows))))
        first : Int.U64 <- require(Int.U64, Int.U64.read(start))
        stop : Int.U64 <- require(Int.U64, Int.U64.read("18446744073709551615"))
        items : M.Items <- require(M.Items, M.assign(rows, first, stop))
        +price : I.Octets <- require(I.Octets, D.hex(maximum))
        total : Total <- collect(items, Batch{id, net, tip, price, sender, sql}, db, "")
        report(total, id, network_name, price, cap, I.rollup(net))
    case _: R.fail(String, "reconcile", "storage", "Incomplete EVM batch")

def read(+db: U32, +id: String, csv: String) -> IO(String):
  do IO<String>:
    fields : C.Lines <- query(db, "SELECT p.chain||':'||p.network,network,chain_id,sender,first_nonce,items,b.tip,price,cap FROM evm_batches b JOIN profiles p USING(name) WHERE b.id=? AND lower(p.address)=b.sender", [id], 9n)
    tables : String <- R.scalar(db, "reconcile", "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    decode(fields, db, id, csv, item_sql(Plan.has(tables, "evm_attempts")))
