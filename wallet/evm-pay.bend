import Base
import ./base-oracle.bend as Oracle
import ./base-fees.bend as Fees
import ./rpc.bend as Rpc
import ./evm-budget.bend as Budget
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./evm-reserve.bend as Reserve
import ./core.bend as Core
import ./watch.bend as W
import ./store.bend as Store
import ./profile.bend as Profile
import ../evm/intent.bend as I
import ../evm/deposit.bend as Deposit
import ../evm/encode.bend as Encode
import ../evm/wire.bend as Wire
import ../input.bend as Input
import ../decoding.bend as Decode
import ../amount.bend as Amount
import ../amount-word.bend as A
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as Json

def invalid(args: List<String>, usage: String) -> IO(Unit):
  match args:
    case Nil{}: IO.die(Unit,2,usage)
    case "--total-fee-cap" <> _: IO.die(Unit,2,"Use GAS_BUDGET for execution. Base cannot enforce a hard total fee cap because data and operator fees can rise before inclusion.")
    case _ <> rest: invalid(rest,usage)

def number(s: String) -> IO(I.Octets):
  do IO<I.Octets>:
    bytes : I.Octets <- E.quantity(s)
    return Wire.trim_zero(bytes)

def pending(net: I.Network, node: Core.Node, address: String, expected: String) -> IO(I.Octets):
  do IO<I.Octets>:
    reply : Json.Val <- Rpc.get(node, "eth_getTransactionCount", [W.string(address), E.tag(Domain.state_tag(net, None{}))])
    text : String <- E.text(Some{reply})
    +nonce : I.Octets <- number(text)
    Input.check(String.eq(Amount.decimal(nonce), expected), "Stale nonce. Sync again")
    return nonce

def empty(reply: Json.Val, why: String) -> IO(Unit):
  Input.check(Core.equals(reply, "0x"), why)

type Call is Data:
  Call{sender: String, to: String, field: String, payload: String, priority: String, cap: String}

def quantity(xs: I.Octets) -> String:
  +s = Decode.hex_encode(xs)
  "0x" ++ Bool.pick(String, String.is_empty(s), "0", String.drop(s, Bool.pick(Nat, String.starts_with(s, "0"), 1n, 0n)))

def gas_bytes(gas: Nat) -> I.Octets:
  Wire.trim_zero(A.octets(4n, Int.Int.bits(32n, gas), []))

def check_budget(ok: Bool, +gas: Nat, price: I.Octets, amount: I.Octets, limit: I.Octets) -> IO(Unit):
  match ok amount:
    case True{} _: IO.pure(Unit, Unit{})
    case False{} Nil{}: IO.die(Unit, 1, "Zero payment value")
    case False{} _:
      IO.die(Unit, 1, "Gas budget exceeded: " ++ Nat.show(gas) ++ " gas needs a maximum fee of " ++ Budget.max_fee(gas, price) ++ " wei; budget " ++ Amount.decimal(limit) ++ " wei")

def require_budget(+gas: Nat, +price: I.Octets, +amount: I.Octets, +limit: I.Octets) -> IO(Unit):
  check_budget(Budget.permitted(gas, price, amount, limit), gas, price, amount, limit)

def response(reply: Core.Reply, context: String) -> IO(Json.Val):
  match reply:
    case Done{value}: IO.pure(Json.Val, value)
    case Fail{Core.Rejected{}}: IO.die(Json.Val, 1, context ++ ": RPC rejected request")
    case Fail{_}: IO.die(Json.Val, 1, context ++ ": missing or invalid RPC response")

def request(node: Core.Node, state: Domain.Tag, call: Call, method: String, gas: I.Octets, context: String) -> IO(Json.Val):
  Call{sender, to, field, payload, priority, cap} = call
  obj : Json.Val = Json.Obj{[(Json.utf8("from"), W.string(sender)), (Json.utf8("to"), W.string(to)), (Json.utf8(field), W.string(payload)), (Json.utf8("gas"), W.string(quantity(gas))), (Json.utf8("maxPriorityFeePerGas"), W.string(priority)), (Json.utf8("maxFeePerGas"), W.string(cap))]}
  do IO<Json.Val>:
    reply : Core.Reply <- Core.request(node, method, [obj, E.tag(state)], 10)
    response(reply, context)

def gas_estimate(node: Core.Node, state: Domain.Tag, call: Call, floor: Nat) -> IO(Nat):
  do IO<Nat>:
    reply : Json.Val <- request(node, state, call, "eth_estimateGas", gas_bytes(Budget.gas_cap()), "Gas estimation failed at limit " ++ Nat.show(Budget.gas_cap()))
    text : String <- E.text(Some{reply})
    xs : I.Octets <- number(text)
    Input.require(Nat, Budget.gas_limit(floor, xs), "Gas estimate exceeds the transaction cap of " ++ Nat.show(Budget.gas_cap()))

def estimate(node: Core.Node, state: Domain.Tag, call: Call, floor: Nat, price: I.Octets, amount: I.Octets, limit: I.Octets) -> IO(Nat):
  do IO<Nat>:
    +gas : Nat <- gas_estimate(node, state, call, floor)
    require_budget(gas, price, amount, limit)
    return gas

def simulate(node: Core.Node, state: Domain.Tag, call: Call, +gas: I.Octets) -> IO(Json.Val):
  request(node, state, call, "eth_call", gas, "Simulation failed at gas limit " ++ Amount.decimal(gas))

def native(node: Core.Node, state: Domain.Tag, call: Call, +gas: I.Octets) -> IO(Unit):
  do IO<Unit>:
    reply : Json.Val <- simulate(node, state, call, gas)
    empty(reply, "Unexpected simulation output at gas limit " ++ Amount.decimal(gas))

def insert(+db: U32, net: I.Network, +id: String, name: String, root: String, +sender: String, +expected: String, block: String, unsigned: String, limit: String) -> IO(Unit):
  do IO<Unit>:
    +chain : String = Reserve.chain(net)
    Reserve.original(db, chain, sender, expected, id)
    Store.execute(db, "INSERT INTO evm_plans(id,name,genesis,sender,nonce,block,raw,chain_id,original,kind,fee_cap) VALUES(?1,?2,?3,?4,?5,?6,?7,?8,?1,'original',?9)", [id, name, root, sender, expected, block, unsigned, chain, limit])

def save(db: U32, net: I.Network, id: String, name: String, root: String, sender: String, expected: String, block: String, unsigned: String, limit: I.Octets) -> IO(Unit):
  insert(db, net, id, name, root, sender, expected, block, unsigned, Amount.decimal(limit))

def code_check(depositing: Bool, code: Json.Val) -> IO(Unit):
  match depositing:
    case False{}: empty(code, "Unexpected recipient code")
    case True{}:
      do IO<Unit>:
        +text : String <- E.text(Some{code})
        Input.check(String.starts_with(text, "0x") && Nat.is_lt(2n, String.length(text)), "Missing HyperCore system contract code")
        _ : I.Octets <- Input.require(I.Octets, Decode.hex(String.drop(text, 2n)), "Invalid system contract code")
        return Unit{}

def stage(+depositing: Bool, args: List<String>, +target: Store.Target) -> IO(Unit):
  match args:
    case [+name, port, +id, +to, +value, +priority, +cap, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        Input.check(Nat.is_eq(String.length(to), 42n) && String.starts_with(to, "0x"), "Expected EVM address")
        recipient : I.Octets <- Input.require(I.Octets, Decode.hex(String.drop(to, 2n)), "Invalid recipient")
        +amount : I.Octets <- number(value)
        Input.check(Bool.not(depositing) || Deposit.valid(amount, Deposit.scale()), Deposit.warning())
        tip : I.Octets <- number(priority)
        +price : I.Octets <- number(cap)
        +limit : I.Octets <- number(budget)
        +floor : Nat = 21000n
        require_budget(floor, price, amount, limit)
        +db : U32 <- Store.payment(target, name, "evm-sync")
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
        +net : I.Network <- E.network(domain)
        Input.check(Bool.not(depositing) || Domain.hyper(net), "hyper-deposit requires a hype profile")
        Input.check(depositing || Bool.not(Domain.hyper(net) && String.eq(to, Deposit.address())), "Use hyper-deposit for the HyperCore system address")
        +sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
        +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
        +block : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
        +expected : String <- Store.scalar(db, "SELECT nonce FROM evm_accounts WHERE name=? AND (length(base),base)<=(length(?2),?2)", [name, Amount.decimal(price)])
        +node : Core.Node <- E.connect(db, net, port, root)
        +state : Domain.Tag = Domain.state_tag(net, Some{block})
        balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.tag(state)])
        raw : String <- E.text(Some{balance})
        +funds : I.Octets <- number(raw)
        code : Json.Val <- Rpc.get(node, "eth_getCode", [W.string(to), E.tag(state)])
        code_check(depositing, code)
        +call : Call = Call{sender, to, "value", value, priority, cap}
        +gas : Nat <- estimate(node, state, call, floor, price, amount, limit)
        Input.check(Budget.covers(gas, price, amount, funds), "Insufficient balance for value and gas")
        +encoded : I.Octets = gas_bytes(gas)
        native(node, state, call, encoded)
        E.check_tip(Domain.hyper(net), db, node, block, "Stale EVM snapshot. Sync again")
        nonce : I.Octets <- pending(net, node, sender, expected)
        +payload : I.Octets = I.preimage(Encode.native(net, nonce, tip, price, encoded, recipient, amount))
        _ : I.Plan <- Input.accepted(I.Plan, I.prepare(payload, net))
        +unsigned : String = "0x" ++ Decode.hex_encode(payload)
        oracle : Maybe<&2,Bool> <- Oracle.context(I.rollup(net),db,node,block)
        quote : Fees.Quote <- Oracle.estimate(oracle,db,node,block,id,unsigned,List.length(&2,Nat,payload),gas,price)
        report : String <- Oracle.check(I.rollup(net),db,node,block,quote,Oracle.le(amount),funds,limit)
        save(db, net, id, name, root, sender, expected, block, unsigned, limit)
        Store.publish(target, db, Oracle.output(unsigned,report))
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN TO VALUE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")

def run(+depositing: Bool, args: List<String>, file: String) -> IO(Unit):
  stage(depositing, args, Store.Standalone{file})

def deposit(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [name, port, id, value, priority, cap, budget]:
      run(True{}, [name, port, id, Deposit.address(), value, priority, cap, budget], file)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN VALUE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
