import Base
import ./base-saved.bend as SavedFees
import ./base-fees.bend as Fees
import ./evm-budget.bend as Budget
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./evm-pay.bend as Pay
import ./evm-speed.bend as S
import ./evm-speed-up.bend as Speed
import ./erc20.bend as ERC
import ./abi.bend as ABI
import ./delta.bend as Delta
import ./store.bend as Store
import ./preview-store.bend as PreviewStore
import ./core.bend as Core
import ./watch.bend as W
import ./result.bend as R
import ../evm/intent.bend as I
import ../evm/token.bend as T
import ../evm/swap.bend as X
import ../evm/vault.bend as V
import ./vault-plan.bend as Plan
import ../evm/uniswap.bend as U
import ../evm/wire.bend as Wire
import ../input.bend as Input
import ../amount.bend as Amount
import ../amount-word.bend as A
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

type Watch is Data:
  Watch{account: String, role: String, contract: String, decimals: String}

def targets(+sender: String, +to: String, +contract: String, +scale: String) -> List<&2, Watch>:
  Watch{sender, "sender", contract, scale} <> Bool.pick(List<&2, Watch>, String.eq(sender, to), [], [Watch{to, "recipient", contract, scale}])

def watches(p: S.Payment, db: U32, id: String) -> IO(List<&2, Watch>):
  match p:
    case S.Vault{+sender,Plan.Pins{_,+v,+a,_},V.Terms{_,_,_,_,+r,_}}:
      IO.pure(List<&2, Watch>, [Watch{sender,"sender","","18"}, Watch{sender,"sender",Plan.address(Bool.pick(I.Octets,r,v,a)),"null"}, Watch{sender,"recipient",Plan.address(Bool.pick(I.Octets,r,a,v)),"null"}])
    case S.Swap{+sender, _, X.Terms{_, _, _, _, a, b, _, _, _, _}}:
      IO.pure(List<&2, Watch>, [Watch{sender,"sender","","18"}, Watch{sender,"sender","0x" ++ D.hex_encode(a),"null"}, Watch{sender,"recipient","0x" ++ D.hex_encode(b),"null"}])
    case S.Native{sender, I.Transfer{_, _, _, _, _, to, _}}:
      IO.pure(List<&2, Watch>, targets(sender, "0x" ++ D.hex_encode(to), "", "18"))
    case S.Token{+sender, T.Payment{_, _, _, _, _, contract, to, _}, _}:
      do IO<List<&2, Watch>>:
        scale : String <- Store.scalar(db, "SELECT CASE scale WHEN '-' THEN 'null' ELSE scale END FROM token_plans WHERE plan=? AND (scale='-' OR (CAST(scale AS INTEGER) BETWEEN 0 AND 255 AND printf('%d',scale)=scale))", [id])
        return Watch{sender, "sender", "", "18"} <> targets(sender, "0x" ++ D.hex_encode(to), "0x" ++ D.hex_encode(contract), scale)

def reader() -> String:
  "0x8be1a57083a1f4df9f437bed6a6ff1ba4d3ec619"

def separate(xs: List<&2, Watch>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Watch{account, _, contract, _} <> rest:
      Bool.not(String.eq(account, reader()) || String.eq(contract, reader())) && separate(rest)

def free(reply: Core.Reply, value: String) -> Bool:
  match reply:
    case Done{result}: Core.equals(result, value)
    case Fail{_}: False{}

def unused(+node: Core.Node, +state: Domain.Tag) -> IO(Bool):
  do IO<Bool>:
    code : Core.Reply <- Core.request(node, "eth_getCode", [W.string(reader()), E.tag(state)], 10)
    balance : Core.Reply <- Core.request(node, "eth_getBalance", [W.string(reader()), E.tag(state)], 10)
    nonce : Core.Reply <- Core.request(node, "eth_getTransactionCount", [W.string(reader()), E.tag(state)], 10)
    return free(code, "0x") && free(balance, "0x0") && free(nonce, "0x0")

# A word selects BALANCE. A contract plus calldata selects STATICCALL and must return one word.
def code() -> String:
  "0x3660201460315760246014600037602060006024600060003560601c5afa3d60201416602b5760006000fd5b60206000f35b6000353160005260206000f3"

def field(k: String, v: String) -> Bytes.Bytes & Json.Val:
  (Json.utf8(k), W.string(v))

def probes(xs: List<&2, Watch>) -> List<Json.Val>:
  match xs:
    case Nil{}: []
    case Watch{address, _, +contract, _} <> rest:
      prefix = Bool.pick(String, String.is_empty(contract), "0x", contract ++ "70a08231")
      data = prefix ++ String.repeat("0", 24n) ++ String.drop(address, 2n)
      Json.Obj{[field("to", reader()), field("gas", "0x30000"), field("gasPrice", "0x0"), field("data", data)]} <> probes(rest)

def call(sender: String, nonce: I.Octets, gas: I.Octets, to: I.Octets, value: I.Octets, data: I.Octets) -> Json.Val:
  Json.Obj{[field("from", sender), field("nonce", Pay.quantity(nonce)), field("to", "0x" ++ D.hex_encode(to)),
    field("value", Pay.quantity(value)), field("data", "0x" ++ D.hex_encode(data)), field("gas", Pay.quantity(gas)), field("gasPrice", "0x0")]}

def payment(p: S.Payment) -> Json.Val:
  match p:
    case S.Vault{sender,Plan.Pins{owner,v,_,_},V.Terms{n,_,_,g,r,x}}: call(sender,n,g,v,[],Plan.calldata(r,owner,x))
    case S.Swap{sender, owner, X.Terms{n, _, _, g, a, b, f, d, x, y}}: call(sender, n, g, U.destination(), [], X.call(owner,a,b,f,d,x,y))
    case S.Native{sender, I.Transfer{_, nonce, _, _, gas, to, value}}: call(sender, nonce, gas, to, value, [])
    case S.Token{sender, T.Payment{_, nonce, _, _, gas, contract, to, units}, _}: call(sender, nonce, gas, contract, [], T.calldata(to, units))

def request(+xs: List<&2, Watch>, p: S.Payment) -> Json.Val:
  calls = List.append(&1, Json.Val, probes(xs), payment(p) <> probes(xs))
  override : Json.Val = Json.Obj{[(Json.utf8(reader()), Json.Obj{[field("code", code())]})]}
  block : Json.Val = Json.Obj{[(Json.utf8("stateOverrides"), override), (Json.utf8("calls"), Json.Arr{calls})]}
  Json.Obj{[(Json.utf8("blockStateCalls"), Json.Arr{[block]}), (Json.utf8("validation"), Json.Flag{False{}})]}

# Only bounded string fields are used. Logs never enter the observations.
def short(v: Json.Val) -> String:
  match v:
    case Json.Str{Bytes.Bytes{+len, buf}}:
      Bool.pick(Unit -> String, U32.is_le(len, 66), _ => Bytes.to_string(Bytes.Bytes{len, buf}), _ => "")(Unit{})
    case _: ""

type Call is Data:
  Call{status: String, data: String, error: Bool}

def fields(xs: List<&1, Bytes.Bytes & Json.Val>, status: String, data: String, error: Bool) -> Call:
  match xs:
    case Nil{}: Call{status, data, error}
    case (key, v) <> rest:
      +name = Bytes.to_string(key)
      +text = short(v)
      fields(rest, Bool.pick(String, String.eq(name, "status"), text, status), Bool.pick(String, String.eq(name, "returnData"), text, data), error || String.eq(name, "error"))

def results(fuel: Nat, xs: List<Json.Val>) -> List<&2, Call>:
  match fuel xs:
    case _ Nil{}: []
    case 1n+p Json.Obj{items} <> rest: fields(items, "", "", False{}) <> results(p, rest)
    case 1n+p _ <> rest: Call{"", "", False{}} <> results(p, rest)
    case 0n _: [Call{"", "", False{}}]

type Block is Data:
  Block{hash: String, number: String, calls: List<&2, Call>}

def array(v: Json.Val) -> List<&2, Call>:
  match v:
    case Json.Arr{items}: results(7n, items)
    case _: []

def update(is_calls: Bool, +name: String, key: String, v: Json.Val, block: Block) -> Block:
  match is_calls block:
    case True{} Block{hash, number, _}: Block{hash, number, array(v)}
    case False{} Block{hash, number, calls}:
      +text = short(v)
      Block{Bool.pick(String, String.eq(name, key), text, hash), Bool.pick(String, String.eq(name, "number"), text, number), calls}

def header(xs: List<&1, Bytes.Bytes & Json.Val>, +key: String, acc: Block) -> Block:
  match xs:
    case Nil{}: acc
    case (k, v) <> rest:
      +name = Bytes.to_string(k)
      header(rest, key, update(String.eq(name, "calls"), name, key, v, acc))

def block(reply: Core.Reply) -> Block:
  match reply:
    case Done{Json.Obj{items}}: header(items, "hash", Block{"", "", []})
    case _: Block{"", "", []}

def fetch(node: Core.Node, method: String, tag: String) -> IO(Block):
  do IO<Block>:
    reply : Core.Reply <- Core.request(node, method, [W.string(tag), Json.Flag{False{}}], 10)
    return block(reply)

def observed(call: Call) -> Maybe<&2, I.Octets>:
  match call:
    case Call{"0x1", data, False{}}: ABI.decode(data)
    case _: None{}

def amount(xs: I.Octets) -> Word(256n):
  A.from_le(32n, List.reverse(&2, Nat, xs))

type Rows is Data:
  Rows{changes: List<&2, String>, missing: List<&2, String>}

def row(before: Maybe<&2, I.Octets>, after: Maybe<&2, I.Octets>, start: String, role: String, tail: Rows) -> Rows:
  match before after tail:
    case Some{+a} Some{+b} Rows{changes, missing}:
      delta = Delta.show(Delta.delta(256n, amount(a), amount(b)))
      text = start ++ ",\"role\":" ++ R.quote(role) ++ ",\"before\":" ++ R.quote(Amount.decimal(a)) ++ ",\"after\":" ++ R.quote(Amount.decimal(b)) ++ ",\"delta\":" ++ R.quote(delta) ++ "}"
      Rows{text <> changes, missing}
    case _ _ Rows{changes, missing}:
      text = start ++ ",\"reason\":\"The node did not return both balances as 32-byte words.\"}"
      Rows{changes, text <> missing}

def rows(xs: List<&2, Watch>, before: List<&2, Call>, after: List<&2, Call>) -> Rows:
  match xs before after:
    case Watch{address, role, +contract, decimals} <> rest a <> left b <> right:
      asset = Bool.pick(String, String.is_empty(contract), "\"kind\":\"native\",\"id\":null", "\"kind\":\"token\",\"id\":" ++ R.quote(contract))
      start = "{\"account\":" ++ R.quote(address) ++ ",\"asset\":{" ++ asset ++ ",\"decimals\":" ++ decimals ++ "}"
      row(observed(a), observed(b), start, role, rows(rest, left, right))
    case _ _ _: Rows{[], []}

def report(status: String, reason: String, point: String, changes: List<&2, String>, missing: List<&2, String>) -> String:
  "\"status\":" ++ R.quote(status) ++ ",\"reason\":" ++ reason ++ ",\"point\":" ++ point ++ ",\"changes\":[" ++ String.join(changes, ",") ++ "],\"missing\":[" ++ String.join(missing, ",") ++ "]"

def unavailable(why: String) -> String:
  report("unavailable", R.quote(why), "null", [], [])

def success(point: String, result: Rows) -> String:
  Rows{changes, +missing} = result
  status = Bool.pick(String, Nat.is_eq(List.length(&2, String, missing), 0n), "complete", "partial")
  report(status, "null", point, changes, missing)

def accepted(result: Maybe<&2, Bool>, point: String, xs: List<&2, Watch>, before: List<&2, Call>, after: List<&2, Call>) -> String:
  match result:
    case Some{True{}}: success(point, rows(xs, before, after))
    case Some{False{}}: report("failed", R.quote("The token refused the transfer."), point, [], [])
    case None{}: unavailable("The payment returned unexpected data.")

type Expected is Data:
  EmptyData{}
  Boolean{}
  Minimum{amount: I.Octets}

def expected(p: S.Payment) -> Expected:
  match p:
    case S.Vault{_,_,_}: Minimum{[]}
    case S.Swap{_, _, X.Terms{_, _, _, _, _, _, _, _, _, y}}: Minimum{y}
    case S.Token{_, _, _}: Boolean{}
    case S.Native{_, _}: EmptyData{}

def outcome(call: Call, token: Expected, point: String, xs: List<&2, Watch>, before: List<&2, Call>, after: List<&2, Call>) -> String:
  match call token:
    case Call{"0x0", _, _} _: report("failed", R.quote("The payment failed in simulation."), point, [], [])
    case Call{"0x1", data, False{}} Minimum{y}: accepted(Maybe.map(&2,I.Octets,Bool,out => I.ordered(y,out),ABI.decode(data)), point, xs, before, after)
    case Call{"0x1", data, False{}} Boolean{}: accepted(ABI.boolean(ABI.reply(data)), point, xs, before, after)
    case Call{"0x1", data, False{}} EmptyData{}: accepted(Bool.pick(Maybe<&2, Bool>, String.eq(data,"0x"), Some{True{}}, None{}), point, xs, before, after)
    case _ _: unavailable("The node did not return a consistent payment result.")

def split(rest: List<&2, Call>, token: Expected, point: String, xs: List<&2, Watch>, before: List<&2, Call>) -> String:
  match rest:
    case call <> after: outcome(call, token, point, xs, before, after)
    case Nil{}: unavailable("The payment result is missing.")

def summarize(valid: Bool, +xs: List<&2, Watch>, token: Expected, point: String, +calls: List<&2, Call>) -> String:
  match valid:
    case False{}: unavailable("The block changed or the simulation results are incomplete.")
    case True{}:
      +n = List.length(&2, Watch, xs)
      split(List.drop(&2, Call, calls, n), token, point, xs, List.take(&2, Call, calls, n))

def height(+s: String) -> Maybe<&2, I.Octets>:
  +hex = String.drop(s, 2n)
  +n = String.length(hex)
  ok = String.starts_with(s, "0x") && Nat.is_lt(0n, n) && Nat.is_le(n, 16n) && (Nat.is_eq(n, 1n) || Bool.not(String.starts_with(hex, "0")))
  Bool.pick(Unit -> Maybe<&2, I.Octets>, ok, _ => D.hex(Bool.pick(String, Nat.is_eq(Nat.mod(n, 2n), 1n), "0", "") ++ hex), _ => None{})(Unit{})

def same(block: Block, hash: String, number: String) -> Bool:
  Block{actual, height, _} = block
  String.eq(actual, hash) && String.eq(height, number)

def unchanged(stable: Bool, node: Core.Node, hash: String, number: String) -> IO(Bool):
  match stable:
    case False{}: IO.pure(Bool, True{})
    case True{}:
      do IO<Bool>:
        latest : Block <- fetch(node, "eth_getBlockByNumber", "latest")
        return same(latest, hash, number)

type Preview is Data:
  Preview{node: Core.Node, hyper: Bool, tip: String, start: I.Octets, targets: List<&2, Watch>, token: Expected}

def verify(h: Maybe<&2, I.Octets>, preview: Preview, +hash: String, +number: String, +zero_parent: Bool, sim: String, +calls: List<&2, Call>) -> IO(String):
  match h preview:
    case None{} _: IO.pure(String, unavailable("The node did not identify the simulated parent."))
    case Some{+bytes} Preview{+node, hyper, +tip, +start, +xs, token}:
      same_height = String.eq(number, Domain.quantity(start))
      advanced = Bool.not(I.ordered(bytes, start))
      consistent = Bool.pick(Bool, String.eq(hash, tip), same_height, advanced)
      next = Word.add(72n, A.from_le(9n, List.reverse(&2, Nat, bytes)), A.from_le(9n, [1n]))
      expected = Bool.pick(String, zero_parent, number, Pay.quantity(Wire.trim_zero(A.octets(9n, next, []))))
      point = "{\"kind\":\"block\",\"id\":" ++ R.quote(hash) ++ ",\"height\":" ++ R.quote(Amount.decimal(bytes)) ++ "}"
      do IO<String>:
        canonical : Block <- fetch(node, "eth_getBlockByNumber", number)
        latest : Bool <- unchanged(Bool.not(hyper) || zero_parent, node, hash, number)
        valid : Bool = consistent && same(canonical, hash, number) && latest && String.eq(sim, expected) && Nat.is_eq(List.length(&2, Call, calls), 1n+Nat.double(List.length(&2, Watch, xs)))
        return summarize(valid, xs, token, point, calls)

def named(block: Block, preview: Preview, +hash: String, zero_parent: Bool, sim: String, calls: List<&2, Call>) -> IO(String):
  Block{actual, +number, _} = block
  observed = Bool.pick(Maybe<&2, I.Octets>, String.eq(hash, actual), height(number), None{})
  verify(observed, preview, hash, number, zero_parent, sim, calls)

def identify(ok: Bool, node: Core.Node, preview: Preview, +hash: String, zero_parent: Bool, sim: String, calls: List<&2, Call>) -> IO(String):
  match ok:
    case False{}: IO.pure(String, unavailable("The simulated parent does not match the requested block."))
    case True{}:
      do IO<String>:
        header : Block <- fetch(node, "eth_getBlockByHash", hash)
        named(header, preview, hash, zero_parent, sim, calls)

def parent(block: Block, +preview: Preview) -> IO(String):
  Block{+parent, sim, calls} = block
  Preview{node, hyper, +tip, _, _, _} = preview
  # Anvil 1.5.1 returns a zero parent and the base height. Require a stable head in this case.
  +zero_parent = String.eq(parent, "0x" ++ String.repeat("0", 64n))
  +hash = Bool.pick(String, zero_parent, tip, parent)
  ok = Maybe.is_some(&2, I.Octets, ABI.decode(hash)) && (hyper || String.eq(hash, tip))
  identify(ok, node, preview, hash, zero_parent, sim, calls)

def simulation(reply: Core.Reply, preview: Preview) -> IO(String):
  match reply:
    case Done{Json.Arr{[Json.Obj{items}]}}:
      parent(header(items, "parentHash", Block{"", "", []}), preview)
    case Fail{Core.Rejected{}}: IO.pure(String, unavailable("The node does not support or refused eth_simulateV1."))
    case _: IO.pure(String, unavailable("The node did not return one simulated block."))

def simulate(ok: Bool, +preview: Preview, state: Domain.Tag, p: S.Payment) -> IO(String):
  match ok preview:
    case False{} _: IO.pure(String, unavailable("The wallet could not verify an unused balance reader address."))
    case True{} Preview{node, _, _, _, xs, _}:
      do IO<String>:
        reply : Core.Reply <- Core.request(node, "eth_simulateV1", [request(xs, p), E.tag(state)], 10)
        simulation(reply, preview)

def start(ok: Bool, h: Maybe<&2, I.Octets>, +node: Core.Node, +net: I.Network, +tip: String, +xs: List<&2, Watch>, token: Expected, p: S.Payment) -> IO(String):
  match ok h:
    case True{} Some{number}:
      +state = Domain.state_tag(net, Some{tip})
      do IO<String>:
        clear : Bool <- unused(node, state)
        simulate(clear && separate(xs), Preview{node, Domain.hyper(net), tip, number, xs, token}, state, p)
    case _ _: IO.pure(String, unavailable("The node did not identify the latest block."))

def preview(head: Block, node: Core.Node, net: I.Network, xs: List<&2, Watch>, token: Expected, p: S.Payment) -> IO(String):
  Block{+tip, number, _} = head
  start(Maybe.is_some(&2, I.Octets, ABI.decode(tip)), height(number), node, net, tip, xs, token, p)

def fee(base: Bool, +db: U32, +id: String, +node: Core.Node, fees: S.Fees, gas: Nat) -> IO(String):
  match base fees:
    case False{} S.Fees{_,price}: IO.pure(String,"{\"max\":" ++ R.quote(Budget.max_fee(gas,price)) ++ "}")
    case True{} S.Fees{_,price}:
      do IO<String>:
        block : String <- Store.scalar(db,"SELECT block FROM evm_plans WHERE id=?",[id])
        E.check_tip(False{},db,node,block,"Stale Base fee estimate. Sync and prepare again.")
        SavedFees.saved(db,id,"preview",Fees.product(32n,gas,List.reverse(&2,Nat,price)))

def simulate_plan(grant: Bool, +node: Core.Node, net: I.Network, p: S.Payment, xs: List<&2,Watch>, token: Expected) -> IO(String):
  match grant:
    case True{}: IO.pure(String,unavailable("Balance previews are unavailable for allowance changes"))
    case False{}:
      do IO<String>:
        head : Block <- fetch(node, "eth_getBlockByNumber", "latest")
        preview(head, node, net, xs, token, p)

def run(file: String, +id: String, port: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.plan(file, id, "evm_plans")
    domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM evm_plans JOIN profiles USING(name) WHERE id=? AND lower(address)=sender", [id])
    +net : I.Network <- E.network(domain)
    address : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
    sender : String <- ERC.contract(address)
    nonce : String <- Store.scalar(db, "SELECT nonce FROM evm_plans WHERE id=?", [id])
    +raw : String <- Store.scalar(db, "SELECT raw FROM evm_plans WHERE id=?", [id])
    +grant : Bool = String.starts_with(raw,"approve:")
    Input.check(I.rollup(net) || Bool.not(grant), "Balance previews are unavailable for allowance changes")
    +p : S.Payment <- Speed.decode(db,id,net, sender, raw)
    token : Expected = expected(p)
    gas : Nat <- Speed.gas(p, nonce)
    xs : List<&2, Watch> <- Bool.pick(Unit -> IO(List<&2,Watch>),grant,_ => IO.pure(List<&2,Watch>,[]),_ => watches(p,db,id))(Unit{})
    root : String <- Store.scalar(db, "SELECT genesis FROM evm_plans WHERE id=?", [id])
    snapshot : PreviewStore.Snapshot <- PreviewStore.capture(db, id)
    +node : Core.Node <- E.connect(db, net, port, root)
    result : String <- simulate_plan(grant,node,net,p,xs,token)
    report : String <- fee(I.rollup(net),db,id,node,S.fees(p),gas)
    PreviewStore.save(db, snapshot, "{\"version\":1,\"plan\":" ++ R.quote(id) ++ "," ++ result ++ ",\"fee\":" ++ report ++ "}")
