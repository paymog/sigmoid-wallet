import Base
import ./erc20.bend as Asset
import ./abi.bend as ABI
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ./evm-pay.bend as Pay
import ./evm-budget.bend as Budget
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./core.bend as Core
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./recover.bend as Recover
import ./store.bend as Store
import ./profile.bend as Profile
import ../evm/token.bend as T
import ../evm/intent.bend as I
import ../input.bend as Input
import ../amount.bend as Amount
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json

def transfer(node: Core.Node, state: Domain.Tag, +sender: String, scale: String, contract: I.Octets, to: I.Octets, +units: I.Octets, tip: I.Octets, cap: I.Octets) -> IO(Pay.Call):
  +address = "0x" ++ D.hex_encode(contract)
  do IO<Pay.Call>:
    available : I.Octets <- Asset.balance(node, state, address, scale, sender)
    Input.check(Budget.covers(0n, [], units, available), "Insufficient token balance")
    return Pay.Call{sender, address, "data", "0x" ++ D.hex_encode(T.calldata(to, units)), Pay.quantity(tip), Pay.quantity(cap)}

def returned_true(result: Json.Val) -> Bool:
  match result:
    case Json.Str{b}: Maybe.default(&2, Bool, ABI.boolean(ABI.reply(Bytes.to_string(b))), False{})
    case _: False{}

def simulate(db: U32, +node: Core.Node, +net: I.Network, +block: String, call: Pay.Call, +gas: I.Octets) -> IO(Unit):
  do IO<Unit>:
    result : Json.Val <- Pay.simulate(node, Domain.state_tag(net, Some{block}), call, gas)
    Input.check(returned_true(result), "ERC-20 simulation did not return true at gas limit " ++ Amount.decimal(gas))
    E.check_tip(Domain.hyper(net), db, node, block, "Stale token simulation. Sync again")

def schema(db: U32) -> IO(Unit):
  Store.execute(db, "CREATE TABLE IF NOT EXISTS token_plans(plan TEXT PRIMARY KEY,scale TEXT)", [])

def observation(hyper: Bool, db: U32, node: Core.Node, id: String) -> IO(String):
  match hyper:
    case True{}: Store.scalar(db, "SELECT block FROM evm_plans WHERE id=?", [id])
    case False{}: E.block(node, "latest")

def saved(+db: U32, id: String, +net: I.Network, +node: Core.Node, sender: String, scale: String, p: T.Payment) -> IO(Unit):
  T.Payment{_, _, tip, cap, gas, contract, to, units} = p
  do IO<Unit>:
    +block : String <- observation(Domain.hyper(net), db, node, id)
    call : Pay.Call <- transfer(node, Domain.state_tag(net, Some{block}), sender, scale, contract, to, units, tip, cap)
    simulate(db, node, net, block, call, gas)

def recheck(token: Bool, +db: U32, +id: String, +node: Core.Node) -> IO(Unit):
  match token:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        scale : String <- Store.scalar(db, "SELECT scale FROM token_plans WHERE plan=?", [id])
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans JOIN profiles USING(name) WHERE id=?", [id])
        +net : I.Network <- E.network(domain)
        sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
        text : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 8n)), "Invalid saved transfer")
        p : T.Payment <- Input.accepted(T.Payment, T.prepare(bytes, net))
        saved(db, id, net, node, sender, scale, p)

def run(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [+name, port, +id, +asset, dest, value, priority, cap, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        to : String <- Asset.contract(dest)
        +recipient : I.Octets <- Input.require(I.Octets, D.hex(String.drop(to, 2n)), "Invalid recipient")
        +amount : I.Octets <- Pay.number(value)
        +tip : I.Octets <- Pay.number(priority)
        +price : I.Octets <- Pay.number(cap)
        +limit : I.Octets <- Pay.number(budget)
        +floor : Nat = 100000n
        Pay.require_budget(floor, price, amount, limit)
        +db : U32 <- Store.snapshot(file, name, "evm-sync")
        Store.token(db, name, asset, "erc20", "evm-token")
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
        +net : I.Network <- E.network(domain)
        +sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
        +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
        +block : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
        +expected : String <- Store.scalar(db, "SELECT nonce FROM evm_accounts WHERE name=? AND (length(base),base)<=(length(?2),?2)", [name, Amount.decimal(price)])
        address : String <- Store.scalar(db, "SELECT contract FROM erc20 WHERE name=? AND id=? AND genesis=? AND block=?", [name,asset,root,block])
        +scale : String <- Store.scalar(db, "SELECT scale FROM erc20 WHERE name=? AND id=?", [name,asset])
        +contract : I.Octets <- Input.require(I.Octets, D.hex(String.drop(address, 2n)), "Invalid token")
        +node : Core.Node <- E.connect(db, net, port, root)
        +state : Domain.Tag = Domain.state_tag(net, Some{block})
        balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.tag(state)])
        raw : String <- E.text(Some{balance})
        funds : I.Octets <- Pay.number(raw)
        +units : I.Octets = Recover.pad(amount, 32n)
        +call : Pay.Call <- transfer(node, state, sender, scale, contract, recipient, units, tip, price)
        +gas : Nat <- Pay.estimate(node, state, call, floor, price, amount, limit)
        Input.check(Budget.covers(gas, price, [], funds), "Insufficient native balance for gas")
        nonce : I.Octets <- Pay.pending(net, node, sender, expected)
        +encoded : I.Octets = Pay.gas_bytes(gas)
        +bytes : I.Octets = T.raw(T.Payment{net, nonce, tip, price, encoded, contract, recipient, units})
        _ : T.Payment <- Input.accepted(T.Payment, T.prepare(bytes, net))
        simulate(db, node, net, block, call, encoded)
        +unsigned : String = "erc20:0x" ++ D.hex_encode(bytes)
        schema(db)
        Store.execute(db, "INSERT INTO token_plans VALUES(?,?)", [id,scale])
        Pay.save(db, net, id, name, root, sender, expected, block, unsigned, limit)
        IO.print(unsigned)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN ASSET TO UNITS PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
