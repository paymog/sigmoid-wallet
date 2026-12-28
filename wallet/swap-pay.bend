import Base
import ./abi.bend as ABI
import ./core.bend as Core
import ./erc20.bend as ERC
import ./evm.bend as E
import ./evm-budget.bend as Budget
import ./evm-domain.bend as Domain
import ./evm-pay.bend as Pay
import ./profile.bend as Profile
import ./rpc.bend as Rpc
import ./store.bend as Store
import ./watch.bend as W
import ../amount.bend as Amount
import ../amount-word.bend as Bytes
import ../decoding.bend as D
import ../evm/intent.bend as I
import ../evm/swap.bend as S
import ../evm/uniswap.bend as U
import ../input.bend as Input
import ../spend/rules.bend as Rules
import bend-kit-json@0.7.3.3/json.bend as Json

def word(value: String) -> IO(I.Octets):
  do IO<I.Octets>:
    w : Word(256n) <- Input.require(Word(256n), Rules.limit(value), "Invalid saved swap amount")
    return Bytes.octets(32n, w, [])

def address(s: String) -> IO(I.Octets):
  Input.require(I.Octets, D.hex(String.drop(s, 2n)), "Invalid EVM address")

def terms(swap: S.Swap) -> S.Terms:
  S.Swap{p, _} = swap
  p

def decode(net: I.Network, sender: String, text: String) -> IO(S.Terms):
  do IO<S.Terms>:
    swap : S.Swap <- Input.require(S.Swap, S.saved(I.profile(net),sender,text), "Invalid saved swap terms")
    return terms(swap)

def gas(estimate: Maybe<&2, I.Octets>, node: Core.Node, state: Domain.Tag, call: Pay.Call, cap: I.Octets, amount: I.Octets, encoded: I.Octets) -> IO(Nat):
  match estimate:
    case Some{budget}: Pay.estimate(node, state, call, 150000n, cap, amount, budget)
    case None{}: Input.require(Nat, Budget.gas_limit(0n, encoded), "Invalid saved gas limit")

def price(db: U32, doc: String, t: I.Octets, +c: I.Octets) -> IO(Unit):
  do IO<Unit>:
    base : String <- Store.scalar(db, "SELECT ?->>'baseFeePerGas'", [doc])
    floor : I.Octets <- Pay.number(base)
    Input.check(I.ordered(floor, c) && I.ordered(t, c), "Maximum gas price below base or priority fee")

type Execution is Data:
  Execution{gas: I.Octets, funds: I.Octets, output: I.Octets}

def limit(e: Execution) -> I.Octets:
  Execution{g,_,_} = e
  g

def funds(e: Execution) -> I.Octets:
  Execution{_,balance,_} = e
  balance

def output(e: Execution) -> I.Octets:
  Execution{_,_,out} = e
  out

def execute(budget: Maybe<&2,I.Octets>, +node: Core.Node, +state: Domain.Tag, +call: Pay.Call, +c: I.Octets, x: I.Octets, g: I.Octets, +kind: String) -> IO(Execution):
  Pay.Call{sender,_,_,_,_,_} = call
  do IO<Execution>:
    balance : Json.Val <- Rpc.get(node, "eth_getBalance", [W.string(sender), E.tag(state)])
    raw : String <- E.text(Some{balance})
    +funds : I.Octets <- Pay.number(raw)
    +units : Nat <- gas(budget, node, state, call, c, x, g)
    Input.check(Budget.covers(units, c, [], funds), "Insufficient ETH for the maximum " ++ kind ++ " fee")
    +limit : I.Octets = Pay.gas_bytes(units)
    result : Json.Val <- Pay.simulate(node, state, call, limit)
    value : String <- E.text(Some{result})
    out : I.Octets <- Input.require(I.Octets, ABI.decode(value), "Invalid " ++ kind ++ " simulation output")
    return Execution{limit,funds,out}

def fresh(preparing: Bool, db: U32, at: String) -> IO(Unit):
  match preparing:
    case False{}: IO.pure(Unit,Unit{})
    case True{}:
      do IO<Unit>:
        ok : String <- Store.scalar(db, "SELECT CASE WHEN CAST(block_time AS INTEGER) BETWEEN max(unixepoch(),CAST(? AS INTEGER))-300 AND unixepoch()+15 THEN 'yes' ELSE 'no' END FROM offer", [at])
        Input.check(String.eq(ok,"yes"), "Stale quote. Request a new quote")

def live(db: U32, deadline: String, at: String) -> IO(Unit):
  do IO<Unit>:
    ok : String <- Store.scalar(db, "SELECT CASE WHEN CAST(? AS INTEGER)>max(unixepoch(),CAST(? AS INTEGER)) THEN 'yes' ELSE 'no' END", [deadline,at])
    Input.check(String.eq(ok,"yes"), "Swap deadline passed. Request a new quote")

def simulate(+db: U32, +node: Core.Node, +block: String, +sender: String, p: S.Terms, +budget: Maybe<&2, I.Octets>) -> IO(String):
  S.Terms{n, +t, +c, g, +a, +b, +f, +d, +x, +y} = p
  +token = "0x" ++ D.hex_encode(a)
  +state : Domain.Tag = Domain.Pinned{block}
  do IO<String>:
    header : Json.Val <- Rpc.get(node, "eth_getBlockByHash", [W.string(block), Json.Flag{False{}}])
    +doc : String = Rpc.json(header)
    stamp : String <- Store.scalar(db, "SELECT ?->>'timestamp'", [doc])
    +at : String <- E.decimal(stamp)
    +deadline : String = Amount.decimal(d)
    live(db,deadline,at)
    +preparing : Bool = Maybe.is_some(&2,I.Octets,budget)
    fresh(preparing,db,at)
    price(db,doc,t,c)
    allowance : I.Octets <- ERC.read_allowance(node, state, token, sender, U.router())
    Input.check(I.ordered(x, allowance), "Insufficient router allowance. Use evm-approve for " ++ Amount.decimal(x) ++ " base units of " ++ token ++ " to " ++ U.router())
    available : I.Octets <- ERC.balance(node, state, token, "-", sender)
    Input.check(I.ordered(x, available), "Insufficient input token balance")
    +owner : I.Octets <- address(sender)
    data : String = "0x" ++ D.hex_encode(S.call(owner, a, b, f, d, x, y))
    +call : Pay.Call = Pay.Call{sender, U.router(), "data", data, Pay.quantity(t), Pay.quantity(c)}
    +execution : Execution <- execute(budget,node,state,call,c,x,g,"swap")
    limit : I.Octets = limit(execution)
    out : I.Octets = output(execution)
    +bytes : I.Octets = S.raw(owner, S.Terms{n,t,c,limit,a,b,f,d,x,y})
    _ : S.Swap <- Input.require(S.Swap, S.decide(bytes, I.Ethereum{}, owner), "Invalid swap terms or fees")
    Input.check(I.ordered(y, out), "Simulated output below the minimum")
    E.check_tip(False{}, db, node, block, "Stale swap simulation. Sync again")
    live(db,deadline,at)
    fresh(preparing,db,at)
    return "swap:0x" ++ D.hex_encode(bytes)

def run(file: String, args: List<String>) -> IO(Unit):
  match args:
    case [+name, port, +id, +quote, priority, maximum, budget]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        tip : I.Octets <- Pay.number(priority)
        +cap : I.Octets <- Pay.number(maximum)
        +limit : I.Octets <- Pay.number(budget)
        +db : U32 <- Store.payment(Store.Standalone{file}, name, "evm-sync")
        domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
        Input.check(String.eq(domain, "eth:mainnet"), "Swaps require Ethereum mainnet")
        Store.execute(db, "CREATE TABLE IF NOT EXISTS swap_plans(plan TEXT PRIMARY KEY,name TEXT,quote TEXT,UNIQUE(name,quote))", [])
        used : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM swap_plans WHERE name=? AND quote=?", [name,quote])
        Input.check(String.eq(used,"0"), "Quote already used. Request a new quote")
        Store.execute(db, "CREATE TEMP TABLE offer AS SELECT q.*,e.tip,e.nonce FROM swap_quotes q JOIN profiles p USING(name) JOIN evm_accounts e USING(name,genesis) WHERE q.name=? AND q.id=? AND q.domain='eth:mainnet' AND q.account=lower(p.address) AND (length(e.base),e.base)<=(length(?3),?3)", [name,quote,Amount.decimal(cap)])
        +root : String <- Store.scalar(db, "SELECT genesis FROM offer", [])
        +sender : String <- Store.scalar(db, "SELECT account FROM offer", [])
        +block : String <- Store.scalar(db, "SELECT tip FROM offer", [])
        +expected : String <- Store.scalar(db, "SELECT nonce FROM offer", [])
        +pin : String <- Store.scalar(db, "SELECT block FROM offer", [])
        +node : Core.Node <- E.connect(db, I.Ethereum{}, port, root)
        pair : String & String <- E.canonical(db, node, pin, "Unknown quote block", "Stale quote block")
        Input.check(E.unchanged(pin, pair), "Quote block changed. Request a new quote")
        nonce : I.Octets <- Pay.pending(I.Ethereum{}, node, sender, expected)
        input : String <- Store.scalar(db, "SELECT token_in FROM offer", [])
        output : String <- Store.scalar(db, "SELECT token_out FROM offer", [])
        fee : String <- Store.scalar(db, "SELECT fee FROM offer", [])
        deadline : String <- Store.scalar(db, "SELECT deadline FROM offer", [])
        amount : String <- Store.scalar(db, "SELECT amount_in FROM offer", [])
        minimum : String <- Store.scalar(db, "SELECT minimum FROM offer", [])
        a : I.Octets <- address(input)
        b : I.Octets <- address(output)
        f : I.Octets <- word(fee)
        d : I.Octets <- word(deadline)
        x : I.Octets <- word(amount)
        y : I.Octets <- word(minimum)
        +unsigned : String <- simulate(db,node,block,sender,S.Terms{nonce,tip,cap,[],a,b,f,d,x,y},Some{limit})
        Pay.save(db,I.Ethereum{},id,name,root,sender,expected,block,unsigned,limit)
        Store.execute(db,"INSERT INTO swap_plans VALUES(?,?,?)",[id,name,quote])
        Store.finish(db)
        IO.print_err("Simulation can become stale before inclusion. The signed call enforces the minimum and deadline. A revert still costs gas.")
        IO.print(unsigned)
    case _: IO.die(Unit,2,"Expected NAME PORT PLAN QUOTE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET")
