import Base
import ./base-oracle.bend as Oracle
import ./base-fees.bend as Fees
import ./evm-batch.bend as M
import ./batch.bend as C
import ./batch-file.bend as FileBatch
import ./evm-pay.bend as Pay
import ./evm-budget.bend as Budget
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./evm-reserve.bend as Reserve
import ./core.bend as Core
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./store.bend as Store
import ./plan.bend as Plan
import ./profile.bend as Profile
import ../evm/intent.bend as I
import ../evm/deposit.bend as Deposit
import ../evm/encode.bend as Encode
import ../evm/wire.bend as Wire
import ../input.bend as Input
import ../decoding.bend as D
import ../amount.bend as Amount
import ../amount-word.bend as A
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as Json

def warning() -> String:
  "Not atomic. Earlier payments can land while later ones do not. A missing nonce blocks later payments. Review, approve and submit each plan in order. Ethereum checks the pending nonce. HyperEVM waits for the latest mined nonce."

def unused(db: U32, tables: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    family : String <- Store.scalar(db, Plan.families(tables), [id])
    Input.check(String.is_empty(family), "Plan name already in use: " ++ id)

def nonce(n: Int.U64) -> I.Octets:
  Int.U64{bits} = n
  Wire.trim_zero(A.octets(8n, bits, []))

type Context is Data:
  Context{db: U32, tables: String, id: String, name: String, net: I.Network, root: String, block: String, sender: String, node: Core.Node, tip: I.Octets, price: I.Octets, oracle: Maybe<&2,Bool>}

def prepare(+ctx: Context, item: M.Item) -> IO(M.Charge & Fees.Quote):
  Context{db, tables, id, name, net, root, block, sender, node, tip, price, oracle} = ctx
  M.Item{C.Row{n, +to, _, +amount, recipient}, +seq} = item
  +plan = M.name(id, n)
  +state = Domain.state_tag(net, Some{block})
  +call : Pay.Call = Pay.Call{sender, to, "value", Pay.quantity(amount), Pay.quantity(tip), Pay.quantity(price)}
  do IO<M.Charge & Fees.Quote>:
    unused(db, tables, plan)
    Input.check(Bool.not(Domain.hyper(net) && String.eq(to, Deposit.address())), "Use hyper-deposit for the HyperCore system address")
    code : Json.Val <- Rpc.get(node, "eth_getCode", [W.string(to), E.tag(state)])
    Pay.code_check(False{}, code)
    +gas : Nat <- Pay.gas_estimate(node, state, call, 21000n)
    +encoded : I.Octets = Pay.gas_bytes(gas)
    Pay.native(node, state, call, encoded)
    +payload : I.Octets = I.preimage(Encode.native(net, nonce(seq), tip, price, encoded, recipient, amount))
    _ : I.Plan <- Input.accepted(I.Plan, I.prepare(payload, net))
    +unsigned : String = "0x" ++ D.hex_encode(payload)
    quote : Fees.Quote <- Oracle.estimate(oracle,db,node,block,plan,unsigned,List.length(&2,Nat,payload),gas,price)
    Pay.insert(db, net, plan, name, root, sender, Int.U64.show(seq), block, unsigned, Budget.max_fee(gas, price))
    return (M.Charge{amount, gas}, quote)

type Prepared is Data:
  Prepared{charges: M.Charges, quote: Fees.Quote}

def charges(saved: Prepared) -> M.Charges:
  Prepared{xs,_} = saved
  xs

def fees(saved: Prepared) -> Fees.Quote:
  Prepared{_,quote} = saved
  quote

def combine(base: Bool, pair: M.Charge & Fees.Quote, result: Prepared) -> Prepared:
  (charge,quote) = pair
  Prepared{tail,total} = result
  Prepared{charge <> tail,Bool.pick(Unit -> Fees.Quote,base,_ => Fees.add(32n,quote,total),_ => Fees.Quote{[],[],[]})(Unit{})}

def save(xs: M.Items, +ctx: Context, +base: Bool) -> IO(Prepared):
  match xs:
    case Nil{}: IO.pure(Prepared, Prepared{[],Fees.Quote{[],[],[]}})
    case item <> rest:
      do IO<Prepared>:
        pair : M.Charge & Fees.Quote <- prepare(ctx, item)
        result : Prepared <- save(rest, ctx, base)
        return combine(base,pair,result)

def run(file: String, +name: String, port: String, +id: String, parsed: M.Rows & String, priority: String, maximum: String, budget: String) -> IO(Unit):
  (+rows, csv) = parsed
  do IO<Unit>:
    Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 60n), "Invalid batch name. Use 1 to 60 letters, digits, underscores or hyphens")
    +tip : I.Octets <- Pay.number(priority)
    +price : I.Octets <- Pay.number(maximum)
    +cap : I.Octets <- Pay.number(budget)
    +db : U32 <- Store.snapshot(file, name, "evm-sync")
    Reserve.migrate(db)
    +tables : String <- Store.scalar(db, "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    unused(db, tables, id)
    domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
    +net : I.Network <- E.network(domain)
    +sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
    +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
    +block : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
    +expected : String <- Store.scalar(db, "SELECT nonce FROM evm_accounts WHERE name=? AND (length(base),base)<=(length(?2),?2)", [name, Amount.decimal(price)])
    first : Int.U64 <- Input.require(Int.U64, Int.U64.read(expected), "Invalid EVM nonce")
    bound : String <- Store.scalar(db, "SELECT coalesce((SELECT nonce FROM evm_plans WHERE chain_id=?1 AND sender=?2 AND (length(nonce),nonce)>=(length(?3),?3) ORDER BY length(nonce),nonce LIMIT 1),'18446744073709551615')", [Reserve.chain(net), sender, expected])
    stop : Int.U64 <- Input.require(Int.U64, Int.U64.read(bound), "Invalid reserved nonce")
    items : M.Items <- Input.require(M.Items, M.assign(rows, first, stop), "Nonce already reserved or exceeds EIP-2681 limit")
    +node : Core.Node <- E.connect(db, net, port, root)
    balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.tag(Domain.state_tag(net, Some{block}))])
    raw : String <- E.text(Some{balance})
    +funds : I.Octets <- Pay.number(raw)
    +base : Bool = I.rollup(net)
    oracle : Maybe<&2,Bool> <- Oracle.context(base,db,node,block)
    +saved : Prepared <- save(items, Context{db, tables, id, name, net, root, block, sender, node, tip, price, oracle},base)
    +charges : M.Charges = charges(saved)
    quote : Fees.Quote = fees(saved)
    Input.check(M.affordable(charges, price, funds, cap, 32n), "Insufficient balance for the batch or aggregate gas budget exceeded")
    E.check_tip(Domain.hyper(net), db, node, block, "Stale EVM snapshot. Sync again")
    _ : I.Octets <- Pay.pending(net, node, sender, expected)
    report : String <- Oracle.check(base,db,node,block,quote,M.columns(charges,32n),funds,cap)
    +count : String = Nat.show(List.length(&2, M.Row, rows))
    FileBatch.save(db, id, csv, "")
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_batches(id TEXT PRIMARY KEY,name TEXT NOT NULL,sender TEXT NOT NULL,chain_id TEXT NOT NULL,genesis TEXT NOT NULL,first_nonce TEXT NOT NULL,items TEXT NOT NULL,tip TEXT NOT NULL,price TEXT NOT NULL,cap TEXT NOT NULL)", [])
    Store.execute(db, "INSERT INTO evm_batches VALUES(?,?,?,?,?,?,?,?,?,?)", [id, name, sender, Reserve.chain(net), root, expected, count, D.hex_encode(tip), D.hex_encode(price), Amount.decimal(cap)])
    Store.finish(db)
    +summary : String = "Saved " ++ count ++ " plans: " ++ id ++ "-1 through " ++ id ++ "-" ++ count ++ ". "
    IO.print(Bool.pick(String,base,Oracle.output("Not atomic. Base submission is unavailable. " ++ summary ++ "Execution budget: " ++ Amount.decimal(cap) ++ " wei.",report),warning() ++ "\n" ++ summary ++ "Maximum fee: " ++ Budget.max_fee(M.gas(charges), price) ++ " wei. Cap: " ++ Amount.decimal(cap) ++ " wei. Run reconcile " ++ id ++ " to see each payment."))

def dispatch(args: List<String>, +file: String) -> IO(Unit):
  match args:
    case [+name, +port, +id, +to, +value, +tip, +price, +cap]:
      Bool.pick(Unit -> IO(Unit), String.eq(to, "--batch"),
        _ => IO.bind(M.Rows & String, Unit, FileBatch.csv(M.Rows, value, text => M.parse(C.lines(text))), parsed => run(file, name, port, id, parsed, tip, price, cap)),
        _ => Pay.run(False{}, [name, port, id, to, value, tip, price, cap], file))(Unit{})
    case other: Pay.invalid(other, "Expected NAME PORT PLAN (TO VALUE | --batch FILE) PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
