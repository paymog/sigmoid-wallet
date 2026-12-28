import Base
import ./evm-speed.bend as S
import ./swap-pay.bend as Swap
import ./vault-pay.bend as Vault
import ../evm/swap.bend as X
import ../evm/vault.bend as V
import ./vault-plan.bend as Plan
import ./base-oracle.bend as Oracle
import ./base-fees.bend as Fees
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
import ../evm/grant.bend as Grant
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

def parse(grant: Bool, token: Bool, net: I.Network, sender: String, +text: String) -> IO(S.Payment):
  match grant token:
    case True{} _:
      do IO<S.Payment>:
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 10n)), "Invalid saved approval")
        p : T.Payment <- Input.accepted(T.Payment, Grant.prepare(bytes, net))
        return S.Token{sender, p, True{}}
    case False{} True{}:
      do IO<S.Payment>:
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 8n)), "Invalid saved transfer")
        p : T.Payment <- Input.accepted(T.Payment, T.prepare(bytes, net))
        return S.Token{sender, p, False{}}
    case False{} False{}:
      do IO<S.Payment>:
        Input.check(String.starts_with(text, "0x"), "Invalid saved payment")
        bytes : I.Octets <- Input.require(I.Octets, D.hex(String.drop(text, 2n)), "Invalid saved payment")
        plan : I.Plan <- Input.accepted(I.Plan, I.prepare(bytes, net))
        return native(sender, plan)

def payment(sender: String, saved: Plan.Saved) -> S.Payment:
  Plan.Saved{pins,V.Request{terms,_}} = saved
  S.Vault{sender,pins,terms}

def other(+net: I.Network, +sender: String, +text: String) -> IO(S.Payment):
  Bool.pick(Unit -> IO(S.Payment), String.starts_with(text,"swap:0x"), _ => do IO<S.Payment>:
    owner : I.Octets <- Swap.address(sender)
    terms : X.Terms <- Swap.decode(net,sender,text)
    return S.Swap{sender,owner,terms},
    _ => parse(String.starts_with(text, "approve:0x"), String.starts_with(text, "erc20:0x"), net, sender, text))(Unit{})

def decode(db: U32, id: String, +net: I.Network, +sender: String, +text: String) -> IO(S.Payment):
  Bool.pick(Unit -> IO(S.Payment), String.starts_with(text,"vault:0x"), _ => do IO<S.Payment>:
    meta : String <- Store.scalar(db,"SELECT " ++ Plan.metadata() ++ " FROM evm_plans e WHERE id=?",[id])
    saved : Plan.Saved <- Input.require(Plan.Saved,Plan.saved(I.profile(net),sender,text,meta),"Invalid saved vault request")
    return payment(sender,saved),
    _ => other(net,sender,text))(Unit{})

def history(+db: U32, +id: String, rows: List<&2, String>, +net: I.Network, +sender: String) -> IO(List<&2, S.Fees>):
  match rows:
    case Nil{}: IO.pure(List<&2, S.Fees>, [])
    case Con{+raw, rest}:
      do IO<List<&2, S.Fees>>:
        p : S.Payment <- decode(db, id, net, sender, raw)
        tail : List<&2, S.Fees> <- history(db, id, rest, net, sender)
        return S.fees(p) <> tail

def require(d: S.Decision) -> IO(Unit):
  match d:
    case S.TooLow{}: IO.die(Unit, 1, "Raise both fees by at least 10% over every earlier plan. Round up to the next wei. The priority fee must be positive and cannot exceed the maximum")
    case S.OverBudget{}: IO.die(Unit, 1, "The maximum total fee exceeds your gas budget")
    case S.Accept{}: IO.pure(Unit, Unit{})

def simulate(+db: U32, +parent: String, id: String, +net: I.Network, +node: Core.Node, +block: String, p: S.Payment) -> IO(String):
  match p:
    case S.Vault{sender,pins,terms}:
      do IO<String>:
        Vault.anchor(Domain.hyper(net),db,node,parent)
        result : Vault.Checked <- Vault.simulate(db,node,net,block,sender,pins,terms,None{})
        return Vault.unsigned(result)
    case S.Swap{sender, _, terms}: Swap.simulate(db, node, block, sender, terms, None{})
    case S.Token{sender, +payment, True{}}:
      do IO<String>:
        asset : String <- Token.identity(db, parent, payment)
        prior : String <- Token.repeat_approval(db, parent, node, net, block, sender, payment)
        Token.payload(True{}, db, id, asset, "", prior, net, payment)
    case S.Token{sender, +payment, False{}}:
      do IO<String>:
        +scale : String <- Store.scalar(db, "SELECT scale FROM token_plans WHERE plan=?", [parent])
        Token.simulate_transfer(db, node, net, block, sender, scale, payment)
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
    case S.Vault{_,_,V.Terms{n,_,_,g,_,_}}: validate(n,expected,g)
    case S.Swap{_, _, X.Terms{n, _, _, g, _, _, _, _, _, _}}: validate(n, expected, g)
    case S.Native{_, I.Transfer{_, nonce, _, _, encoded, _, _}}: validate(nonce, expected, encoded)
    case S.Token{_, T.Payment{_, nonce, _, _, encoded, _, _, _}, _}: validate(nonce, expected, encoded)

def value(p: S.Payment) -> I.Octets:
  match p:
    case S.Native{_, I.Transfer{_, _, _, _, _, _, amount}}: amount
    case _: []

def saved_nonce(p: S.Payment) -> I.Octets:
  match p:
    case S.Vault{_,_,V.Terms{n,_,_,_,_,_}}: n
    case S.Swap{_, _, X.Terms{n, _, _, _, _, _, _, _, _, _}}: n
    case S.Native{_, I.Transfer{_, nonce, _, _, _, _, _}}: nonce
    case S.Token{_, T.Payment{_, nonce, _, _, _, _, _, _}, _}: nonce

def funded(+candidate: S.Payment, units: Nat, price: I.Octets, funds: I.Octets) -> IO(S.Payment):
  do IO<S.Payment>:
    Input.check(B.covers(units, price, value(candidate), funds), "Insufficient balance for value and gas")
    return candidate

def replace(cancel: Bool, net: I.Network, node: Core.Node, state: Domain.Tag, +sender: String, p: S.Payment, gas: Nat, +tip: I.Octets, +price: I.Octets, budget: I.Octets, funds: I.Octets) -> IO(S.Payment):
  match cancel:
    case False{}: funded(S.reprice(p, tip, price), gas, price, funds)
    case True{}:
      +call : Pay.Call = Pay.Call{sender, sender, "value", "0x0", Pay.quantity(tip), Pay.quantity(price)}
      do IO<S.Payment>:
        addr : I.Octets <- Input.require(I.Octets, D.hex(String.drop(sender, 2n)), "Invalid sender")
        +units : Nat <- Pay.gas_estimate(node, state, call, 21000n)
        require(S.decide(True{}, B.covers(units, price, [], budget)))
        funded(S.Native{sender, S.cancel(net, addr, saved_nonce(p), tip, price, Pay.gas_bytes(units))}, units, price, funds)

def estimate(base: Bool, +db: U32, +node: Core.Node, +block: String, id: String, +text: String, +p: S.Payment, nonce: String, price: I.Octets, funds: I.Octets, limit: I.Octets) -> IO(String):
  match base:
    case False{}: IO.pure(String,"")
    case True{}:
      do IO<String>:
        units : Nat <- gas(p,nonce)
        oracle : Maybe<&2,Bool> <- Oracle.context(True{},db,node,block)
        q : Fees.Quote <- Oracle.estimate(oracle,db,node,block,id,text,Oracle.size(text),units,price)
        Oracle.check(True{},db,node,block,q,Oracle.le(value(p)),funds,limit)

def warning(cancel: Bool, parent: String) -> IO(Unit):
  match cancel:
    case False{}: IO.pure(Unit, Unit{})
    case True{}: IO.print_err("Cancellation of plan " ++ parent ++ " is not guaranteed. The original payment can still confirm first. If the cancellation confirms first, you pay its fee.")

def run(+cancel: Bool, args: List<String>, file: String) -> IO(Unit):
  match args:
    case [+parent, port, +id, priority, maximum, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        +tip : I.Octets <- Pay.number(priority)
        +price : I.Octets <- Pay.number(maximum)
        +limit : I.Octets <- Pay.number(budget)
        +db : U32 <- Store.plan(file, parent, "evm_plans")
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans JOIN profiles USING(name) WHERE id=?", [parent])
        +net : I.Network <- E.network(domain)
        Oracle.planned(I.rollup(net),db,parent)
        Reserve.migrate(db)
        used : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM evm_plans WHERE id=?", [id])
        Input.check(String.eq(used, "0"), "Choose a new plan name")
        +sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [parent])
        +nonce : String <- Store.scalar(db, "SELECT nonce FROM evm_plans WHERE id=?", [parent])
        Reserve.admit(db, Reserve.chain(net), sender, nonce, id, Bool.pick(F.Role, cancel, F.Cancellation{parent}, F.SpeedUp{parent}))
        state : String <- Store.scalar(db, "SELECT state FROM evm_plans WHERE id=?", [parent])
        Input.check(Bool.not(String.starts_with(state, "confirmed")), "The original payment is already confirmed")
        +raw : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [parent])
        +p : S.Payment <- decode(db, parent, net, sender, raw)
        +originalGas : Nat <- gas(p, nonce)
        rows : String <- Store.scalar(db, "SELECT group_concat(raw,',') FROM evm_plans WHERE original=?", [parent])
        prior : List<&2, S.Fees> <- history(db, parent, String.split(rows, ','), net, sender)
        require(S.check(prior, Bool.pick(Nat, cancel, 21000n, originalGas), tip, price, limit))
        root : String <- Store.scalar(db, "SELECT genesis FROM evm_plans WHERE id=?", [parent])
        +node : Core.Node <- E.connect(db, net, port, root)
        +block : String <- E.block(node, "latest")
        synced : String <- Bool.pick(Unit -> IO(String),I.rollup(net),_ => Store.scalar(db,"SELECT tip FROM evm_accounts JOIN evm_plans USING(name,genesis) WHERE id=?",[parent]),_ => IO.pure(String,block))(Unit{})
        Input.check(String.eq(synced,block),"Sync the Base account before replacing this payment")
        +stateTag : Domain.Tag = Domain.state_tag(net, Some{block})
        current : String <- E.read(node, "eth_getTransactionCount", sender, E.tag(stateTag))
        Input.check(String.eq(current, nonce), "Stale nonce. Check the payment status before you continue")
        balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.tag(stateTag)])
        text : String <- E.text(Some{balance})
        +funds : I.Octets <- Pay.number(text)
        +candidate : S.Payment <- replace(cancel, net, node, stateTag, sender, p, originalGas, tip, price, limit, funds)
        +unsigned : String <- simulate(db, parent, id, net, node, block, candidate)
        report : String <- estimate(I.rollup(net),db,node,block,id,unsigned,candidate,nonce,price,funds,limit)
        kind : String = Bool.pick(String, cancel, "cancellation", "speed-up")
        Store.execute(db, "INSERT INTO evm_plans(id,name,genesis,sender,nonce,block,raw,chain_id,original,kind,fee_cap) SELECT ?,name,genesis,sender,nonce,?,?,chain_id,id,?,? FROM evm_plans WHERE id=?", [id, block, unsigned, kind, Amount.decimal(limit), parent])
        Store.finish(db)
        warning(cancel, parent)
        IO.print(Oracle.output(unsigned,report))
    case _: IO.die(Unit, 2, "Expected ORIGINAL PORT NEW_PLAN PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
