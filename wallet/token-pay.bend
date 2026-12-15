import Base
import ./erc20.bend as Asset
import ./evm-pay.bend as Pay
import ./evm.bend as E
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

def quantity(xs: I.Octets) -> String:
  +s = D.hex_encode(xs)
  "0x" ++ Bool.pick(String, String.is_empty(s), "0", String.drop(s, Bool.pick(Nat, String.starts_with(s, "0"), 1n, 0n)))

def simulate(+node: Core.Node, +block: String, +sender: String, scale: String, p: T.Payment) -> IO(Unit):
  T.Payment{_, _, tip, cap, _, contract, to, +units} = p
  +address = "0x" ++ D.hex_encode(contract)
  data = "0x" ++ D.hex_encode(T.calldata(to, units))
  do IO<Unit>:
    available : I.Octets <- Asset.balance(node, block, address, scale, sender)
    Input.check(I.ordered(units, available), "Insufficient token balance")
    obj : Json.Val = Json.Obj{[(Json.utf8("from"), W.string(sender)), (Json.utf8("to"), W.string(address)), (Json.utf8("data"), W.string(data)), (Json.utf8("gas"), W.string("0x186a0")), (Json.utf8("maxFeePerGas"), W.string(quantity(cap))), (Json.utf8("maxPriorityFeePerGas"), W.string(quantity(tip)))]}
    result : Json.Val <- Rpc.get(node, "eth_call", [obj, E.pinned(block)])
    Input.check(Core.equals(result, "0x" ++ String.repeat("0", 63n) ++ "1"), "ERC-20 simulation did not return true")
    latest : String <- E.block(node, "latest")
    Input.check(String.eq(latest, block), "Stale token simulation. Sync again")

def schema(db: U32) -> IO(Unit):
  Store.execute(db, "CREATE TABLE IF NOT EXISTS token_plans(plan TEXT PRIMARY KEY,scale TEXT)", [])

def recheck(token: Bool, +db: U32, +id: String, +node: Core.Node) -> IO(Unit):
  match token:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        scale : String <- Store.scalar(db, "SELECT scale FROM token_plans WHERE plan=?", [id])
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans JOIN profiles USING(name) WHERE id=?", [id])
        net : I.Network <- E.network(domain)
        sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
        text : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 8n)), "Invalid saved transfer")
        p : T.Payment <- Input.accepted(T.Payment, T.prepare(bytes, net))
        block : String <- E.block(node, "latest")
        simulate(node, block, sender, scale, p)

def run(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [+name, port, +id, +asset, dest, value, priority, cap, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        to : String <- Asset.contract(dest)
        recipient : I.Octets <- Input.require(I.Octets, D.hex(String.drop(to, 2n)), "Invalid recipient")
        +amount : I.Octets <- Pay.number(value)
        tip : I.Octets <- Pay.number(priority)
        +price : I.Octets <- Pay.number(cap)
        limit : I.Octets <- Pay.number(budget)
        +maximum : I.Octets = Pay.maximum(100000n, price, [])
        Input.check(Nat.is_lt(0n, List.length(&2, Nat, amount)) && I.ordered(maximum, limit), "Zero token value or gas budget exceeded")
        +db : U32 <- Store.open(file)
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
        +net : I.Network <- E.network(domain)
        +sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
        +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
        +block : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
        +expected : String <- Store.scalar(db, "SELECT nonce FROM evm_accounts WHERE name=? AND (length(base),base)<=(length(?2),?2)", [name, Amount.decimal(price)])
        address : String <- Store.scalar(db, "SELECT contract FROM erc20 WHERE name=? AND id=? AND genesis=? AND block=?", [name,asset,root,block])
        +scale : String <- Store.scalar(db, "SELECT scale FROM erc20 WHERE name=? AND id=?", [name,asset])
        contract : I.Octets <- Input.require(I.Octets, D.hex(String.drop(address, 2n)), "Invalid token")
        +node : Core.Node <- E.connect(net, port, root)
        balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.pinned(block)])
        raw : String <- E.text(Some{balance})
        funds : I.Octets <- Pay.number(raw)
        Input.check(I.ordered(maximum, funds), "Insufficient native balance for gas")
        nonce : I.Octets <- Pay.pending(node, sender, expected)
        +payment : T.Payment = T.Payment{net, nonce, tip, price, [1n,134n,160n], contract, recipient, Recover.pad(amount, 32n)}
        +bytes : I.Octets = T.raw(payment)
        _ : T.Payment <- Input.accepted(T.Payment, T.prepare(bytes, net))
        simulate(node, block, sender, scale, payment)
        +unsigned : String = "erc20:0x" ++ D.hex_encode(bytes)
        schema(db)
        Store.execute(db, "INSERT INTO token_plans VALUES(?,?)", [id,scale])
        Pay.save(db, id, name, root, sender, expected, block, unsigned)
        IO.print(unsigned)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN ASSET TO UNITS PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
