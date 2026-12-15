import Base
import ./rpc.bend as Rpc
import ./evm.bend as E
import ./core.bend as Core
import ./watch.bend as W
import ./store.bend as Store
import ./profile.bend as Profile
import ../evm/intent.bend as I
import ../evm/encode.bend as Encode
import ../evm/wire.bend as Wire
import ../input.bend as Input
import ../decoding.bend as Decode
import ../amount.bend as Amount
import bend-kit-json@0.7.3.3/json.bend as Json

def number(s: String) -> IO(I.Octets):
  do IO<I.Octets>:
    bytes : I.Octets <- E.quantity(s)
    return Wire.trim_zero(bytes)

def digit(xs: I.Octets) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, _}:
      x

def cost(fuel: Nat, +gas: Nat, +price: I.Octets, +value: I.Octets, carry: Nat, acc: I.Octets) -> I.Octets:
  match fuel:
    case 0n:
      Wire.trim_zero(acc)
    case 1n+k:
      +sum = Nat.add(carry, Nat.add(digit(value), Nat.mul(gas, digit(price))))
      cost(k, gas, List.drop(&2, Nat, price, 1n), List.drop(&2, Nat, value, 1n), Nat.div(sum, 256n), Nat.mod(sum, 256n) <> acc)

def maximum(gas: Nat, price: I.Octets, value: I.Octets) -> I.Octets:
  cost(35n, gas, List.reverse(&2, Nat, price), List.reverse(&2, Nat, value), 0n, [])

def pending(node: Core.Node, address: String, expected: String) -> IO(I.Octets):
  do IO<I.Octets>:
    reply : Json.Val <- Rpc.get(node, "eth_getTransactionCount", [W.string(address), W.string("pending")])
    text : String <- E.text(Some{reply})
    +nonce : I.Octets <- number(text)
    Input.check(String.eq(Amount.decimal(nonce), expected), "Stale nonce. Sync again")
    return nonce

def empty(reply: Json.Val, why: String) -> IO(Unit):
  Input.check(Core.equals(reply, "0x"), why)

def simulate(+node: Core.Node, +block: String, sender: String, +to: String, value: String, priority: String, cap: String) -> IO(Unit):
  obj : Json.Val = Json.Obj{[(Json.utf8("from"), W.string(sender)), (Json.utf8("to"), W.string(to)), (Json.utf8("value"), W.string(value)), (Json.utf8("gas"), W.string("0x5208")), (Json.utf8("maxPriorityFeePerGas"), W.string(priority)), (Json.utf8("maxFeePerGas"), W.string(cap))]}
  do IO<Unit>:
    code : Json.Val <- Rpc.get(node, "eth_getCode", [W.string(to), E.pinned(block)])
    empty(code, "Unexpected recipient code")
    reply : Json.Val <- Rpc.get(node, "eth_call", [obj, E.pinned(block)])
    empty(reply, "Unexpected simulation output")
    latest : String <- E.block(node, "latest")
    Input.check(String.eq(block, latest), "Stale EVM snapshot. Sync again")

def save(+db: U32, id: String, name: String, root: String, sender: String, expected: String, block: String, unsigned: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_plans(id TEXT PRIMARY KEY,name TEXT,genesis TEXT,sender TEXT,nonce TEXT,block TEXT,raw TEXT,state TEXT DEFAULT 'prepared',UNIQUE(genesis,sender,nonce))", [])
    Store.execute(db, "INSERT INTO evm_plans(id,name,genesis,sender,nonce,block,raw) VALUES(?,?,?,?,?,?,?)", [id, name, root, sender, expected, block, unsigned])
    Store.finish(db)

def run(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [+name, port, +id, +to, +value, +priority, +cap, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        Input.check(Nat.is_eq(String.length(to), 42n) && String.starts_with(to, "0x"), "Expected EVM address")
        recipient : I.Octets <- Input.require(I.Octets, Decode.hex(String.drop(to, 2n)), "Invalid recipient")
        +amount : I.Octets <- number(value)
        tip : I.Octets <- number(priority)
        +price : I.Octets <- number(cap)
        limit : I.Octets <- number(budget)
        Input.check(Nat.is_lt(0n, List.length(&2, Nat, amount)) && I.ordered(maximum(21000n, price, []), limit), "Zero value or gas budget exceeded")
        +db : U32 <- Store.open(file)
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
        +net : I.Network <- E.network(domain)
        +sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
        +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
        +block : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
        +expected : String <- Store.scalar(db, "SELECT nonce FROM evm_accounts WHERE name=? AND (length(base),base)<=(length(?2),?2)", [name, Amount.decimal(price)])
        +node : Core.Node <- E.connect(net, port, root)
        balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.pinned(block)])
        raw : String <- E.text(Some{balance})
        funds : I.Octets <- number(raw)
        Input.check(I.ordered(maximum(21000n, price, amount), funds), "Insufficient balance for value and gas")
        simulate(node, block, sender, to, value, priority, cap)
        nonce : I.Octets <- pending(node, sender, expected)
        +payload : I.Octets = I.preimage(Encode.native(net, nonce, tip, price, recipient, amount))
        _ : I.Plan <- Input.accepted(I.Plan, I.prepare(payload, net))
        +unsigned : String = "0x" ++ Decode.hex_encode(payload)
        save(db, id, name, root, sender, expected, block, unsigned)
        IO.print(unsigned)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN TO VALUE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
