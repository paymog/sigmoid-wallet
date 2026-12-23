import Base
import ./evm-speed.bend as S
import ./evm-family.bend as F
import ./evm-reserve.bend as Reserve
import ./evm-pay.bend as Pay
import ./evm-budget.bend as B
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./token-pay.bend as Token
import ./store.bend as Store
import ./core.bend as Core
import ./profile.bend as Profile
import ./rpc.bend as Rpc
import ./watch.bend as W
import ../evm/intent.bend as I
import ../evm/token.bend as T
import ../evm/encode.bend as Encode
import ../evm/wire.bend as Wire
import ../evm/deposit.bend as Deposit
import ../amount.bend as Amount
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json

def native(sender: String, plan: I.Plan) -> S.Payment:
  I.Plan{_, _, _, t} = plan
  S.Native{sender, t}

def decode(token: Bool, net: I.Network, sender: String, text: String) -> IO(S.Payment):
  match token:
    case True{}:
      do IO<S.Payment>:
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 8n)), "Invalid saved transfer")
        p : T.Payment <- Input.accepted(T.Payment, T.prepare(bytes, net))
        return S.Token{sender, p}
    case False{}:
      do IO<S.Payment>:
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 2n)), "Invalid saved payment")
        plan : I.Plan <- Input.accepted(I.Plan, I.prepare(bytes, net))
        return native(sender, plan)

def history(rows: List<&2, String>, +net: I.Network) -> IO(List<&2, S.Fees>):
  match rows:
    case Nil{}: IO.pure(List<&2, S.Fees>, [])
    case Con{+raw, rest}:
      do IO<List<&2, S.Fees>>:
        p : S.Payment <- decode(String.starts_with(raw, "erc20:"), net, "", raw)
        tail : List<&2, S.Fees> <- history(rest, net)
        return S.fees(p) <> tail

def require(d: S.Decision) -> IO(Unit):
  match d:
    case S.TooLow{}: IO.die(Unit, 1, "Raise both fees by at least 10% over every earlier plan. Round up to the next wei. The priority fee must be positive and cannot exceed the maximum")
    case S.OverBudget{}: IO.die(Unit, 1, "The maximum total fee exceeds your gas budget")
    case S.Accept{}: IO.pure(Unit, Unit{})

def simulate(+db: U32, parent: String, id: String, +net: I.Network, +node: Core.Node, +block: String, p: S.Payment) -> IO(String):
  match p:
    case S.Token{sender, +payment}:
      T.Payment{_, _, tip, price, encoded, contract, to, units} = payment
      do IO<String>:
        +scale : String <- Store.scalar(db, "SELECT scale FROM token_plans WHERE plan=?", [parent])
        call : Pay.Call <- Token.transfer(node, Domain.state_tag(net, Some{block}), sender, scale, contract, to, units, tip, price)
        Token.simulate(db, node, net, block, call, encoded)
        Store.execute(db, "INSERT INTO token_plans VALUES(?,?)", [id, scale])
        return "erc20:0x" ++ D.hex_encode(T.raw(payment))
    case S.Native{sender, +transfer}:
      I.Transfer{_, _, tip, price, +gas, to, value} = transfer
      +address = "0x" ++ D.hex_encode(to)
      +state = Domain.state_tag(net, Some{block})
      do IO<String>:
        code : Json.Val <- Rpc.get(node, "eth_getCode", [W.string(address), E.tag(state)])
        Pay.code_check(Domain.hyper(net) && String.eq(address, Deposit.address()), code)
        Pay.native(node, state, Pay.Call{sender, address, "value", Pay.quantity(value), Pay.quantity(tip), Pay.quantity(price)}, gas)
        E.check_tip(Domain.hyper(net), db, node, block, "Stale simulation. Try again")
        return "0x" ++ D.hex_encode(Wire.packet(Encode.fields(transfer)))

def validate(nonce: I.Octets, expected: String, encoded: I.Octets) -> IO(Nat):
  do IO<Nat>:
    Input.check(String.eq(Amount.decimal(nonce), expected), "Saved payment nonce does not match")
    Input.require(Nat, B.gas_limit(0n, encoded), "Invalid saved gas limit")

def gas(p: S.Payment, expected: String) -> IO(Nat):
  match p:
    case S.Native{_, I.Transfer{_, nonce, _, _, encoded, _, _}}: validate(nonce, expected, encoded)
    case S.Token{_, T.Payment{_, nonce, _, _, encoded, _, _, _}}: validate(nonce, expected, encoded)

def value(p: S.Payment) -> I.Octets:
  match p:
    case S.Native{_, I.Transfer{_, _, _, _, _, _, amount}}: amount
    case S.Token{_, _}: []

def run(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [+parent, port, +id, priority, maximum, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        +tip : I.Octets <- Pay.number(priority)
        +price : I.Octets <- Pay.number(maximum)
        limit : I.Octets <- Pay.number(budget)
        +db : U32 <- Store.plan(file, parent, "evm_plans")
        Reserve.migrate(db)
        used : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM evm_plans WHERE id=?", [id])
        Input.check(String.eq(used, "0"), "Choose a new plan name")
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans JOIN profiles USING(name) WHERE id=?", [parent])
        +net : I.Network <- E.network(domain)
        +sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [parent])
        +nonce : String <- Store.scalar(db, "SELECT nonce FROM evm_plans WHERE id=?", [parent])
        Reserve.admit(db, Reserve.chain(net), sender, nonce, id, F.SpeedUp{parent})
        state : String <- Store.scalar(db, "SELECT state FROM evm_plans WHERE id=?", [parent])
        Input.check(Bool.not(String.starts_with(state, "confirmed")), "The original payment is already confirmed")
        +raw : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [parent])
        +p : S.Payment <- decode(String.starts_with(raw, "erc20:"), net, sender, raw)
        +units : Nat <- gas(p, nonce)
        rows : String <- Store.scalar(db, "SELECT group_concat(raw,',') FROM evm_plans WHERE original=?", [parent])
        prior : List<&2, S.Fees> <- history(String.split(rows, ','), net)
        require(S.check(prior, units, tip, price, limit))
        root : String <- Store.scalar(db, "SELECT genesis FROM evm_plans WHERE id=?", [parent])
        +node : Core.Node <- E.connect(db, net, port, root)
        +block : String <- E.block(node, "latest")
        +stateTag : Domain.Tag = Domain.state_tag(net, Some{block})
        current : String <- E.read(node, "eth_getTransactionCount", sender, E.tag(stateTag))
        Input.check(String.eq(current, nonce), "Stale nonce. Check the payment status before you continue")
        balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.tag(stateTag)])
        text : String <- E.text(Some{balance})
        funds : I.Octets <- Pay.number(text)
        Input.check(B.covers(units, price, value(p), funds), "Insufficient balance for value and gas")
        +unsigned : String <- simulate(db, parent, id, net, node, block, S.reprice(p, tip, price))
        Store.execute(db, "INSERT INTO evm_plans(id,name,genesis,sender,nonce,block,raw,chain_id,original,kind) SELECT ?,name,genesis,sender,nonce,?,?,chain_id,id,'speed-up' FROM evm_plans WHERE id=?", [id, block, unsigned, parent])
        Store.finish(db)
        IO.print(unsigned)
    case _: IO.die(Unit, 2, "Expected ORIGINAL PORT NEW_PLAN PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
