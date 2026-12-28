import Base
import ./identifier.bend as N

def Names() -> Data: List<&2, String>

type Value is Data:
  Str{s: String}
  Num{s: String}
  Obj{fields: List<&2, Value>}
  Field{key: String, value: Value}
  Other{}
  Absent{}

def get(fields: List<&2, Value>, +key: String) -> Value:
  match fields:
    case []: Absent{}
    case Field{name, v} <> tail: Bool.pick(Value, String.eq(name, key), v, get(tail, key))
    case _: Other{}

def field(value: Value, key: String) -> Value:
  match value:
    case Obj{fields}: get(fields, key)
    case _: Absent{}

type Read is Data:
  Funds{}
  Activity{}
  Receive{}

type ReadTool is Data:
  Profiles{}
  Snapshot{read: Read}
  Status{simulate: Bool}
  Preview{}
  Unknown{}

type Shape is Data:
  Empty{}
  Single{}
  Pair{}
  Extra{}

type Call is Data:
  Listing{grant: Names}
  Account{profile: String, read: Read}
  Payment{profile: String, id: String, simulate: Bool}
  Evaluate{profile: String, args: Value}

type Decision is Data:
  Allow{call: Call}
  Invalid{}
  Missing{}

def tool(+s: String) -> ReadTool:
  Bool.pick(ReadTool,String.eq(s,"profiles"),Profiles{},
  Bool.pick(ReadTool,String.eq(s,"balance"),Snapshot{Funds{}},
  Bool.pick(ReadTool,String.eq(s,"history"),Snapshot{Activity{}},
  Bool.pick(ReadTool,String.eq(s,"addresses"),Snapshot{Receive{}},
  Bool.pick(ReadTool,String.eq(s,"status"),Status{False{}},
  Bool.pick(ReadTool,String.eq(s,"simulate_plan"),Status{True{}},
  Bool.pick(ReadTool,String.eq(s,"preview_payment"),Preview{},Unknown{})))))))

def known(name: Value) -> ReadTool:
  match name:
    case Str{s}: tool(s)
    case _: Unknown{}
def args(values: Value) -> Shape:
  match values:
    case Absent{}: Empty{}
    case Obj{[]}: Empty{}
    case Obj{[_]}: Single{}
    case Obj{[_, _]}: Pair{}
    case _: Extra{}

def member(+p: String, grant: Names) -> Bool:
  match grant:
    case []: False{}
    case name <> rest: String.eq(p, name) || member(p, rest)

type Access is Data:
  Malformed{}
  Denied{}
  Granted{p: String}

def access(valid: Bool, allowed: Bool, p: String) -> Access:
  match valid allowed:
    case True{} True{}: Granted{p}
    case True{} False{}: Denied{}
    case False{} _: Malformed{}

def scope(profile: Value, grant: Names) -> Access:
  match profile:
    case Str{+p}: access(N.public(p, 32n), member(p, grant), p)
    case _: Malformed{}

def account(who: Access, read: Read) -> Decision:
  match who:
    case Granted{p}: Allow{Account{p, read}}
    case Denied{}: Missing{}
    case Malformed{}: Invalid{}

def payment(who: Access, id: String, simulate: Bool) -> Decision:
  match who:
    case Granted{p}: Allow{Payment{p, id, simulate}}
    case Denied{}: Missing{}
    case Malformed{}: Invalid{}

def evaluate(who: Access, args: Value) -> Decision:
  match who:
    case Granted{p}: Allow{Evaluate{p, args}}
    case Denied{}: Missing{}
    case Malformed{}: Invalid{}

def dispatch(tool: ReadTool, shape: Shape, id: Value, who: Access, grant: Names, values: Value) -> Decision:
  match tool shape id:
    case Profiles{} Empty{} _: Allow{Listing{grant}}
    case Snapshot{read} Single{} _: account(who, read)
    case Status{sim} Pair{} Str{+plan}: Bool.pick(Decision, N.public(plan, 64n), payment(who, plan, sim), Invalid{})
    case Preview{} _ _: evaluate(who, values)
    case _ _ _: Invalid{}

def call(name: Value, +values: Value, +grant: Names) -> Decision:
  dispatch(known(name), args(values), field(values, "plan"), scope(field(values, "profile"), grant), grant, values)

type Endpoint is Data:
  Endpoint{port: String, cookie: String}

type Nodes is Data:
  End{}
  Grant{profile: String, endpoint: Endpoint, tail: Nodes}

def node(+p: String, nodes: Nodes) -> Maybe<&2, Endpoint>:
  match nodes:
    case End{}: None{}
    case Grant{name, e, rest}: Bool.pick(Maybe<&2, Endpoint>, String.eq(p, name), Some{e}, node(p, rest))

type Terms is Data:
  Bitcoin{rate: String, cap: String}
  Evm{asset: Maybe<&2, String>, priority: String, price: String, budget: String}
  Sol{asset: Maybe<&2, String>, cap: String, compute: Maybe<&2, +Sigma<String, _ => String>>}
  Spot{}

type Intent is Data:
  Intent{to: String, amount: String, terms: Terms}

def destination(call: Call, nodes: Nodes) -> Maybe<&2, Endpoint>:
  match call:
    case Evaluate{p,_}: node(p,nodes)
    case Payment{p,_,True{}}: node(p,nodes)
    case _: None{}

type Argument is Data:
  Literal{value: String}
  Quantity{decimal: String}
  Scale8{units: String}

def Arguments() -> Data: List<&2, Argument>

type Command is Data:
  Btc{args: Arguments}
  Native{args: Arguments}
  Token{args: Arguments}
  Lamports{args: Arguments}
  Spl{args: Arguments}
  Hyper{to: String, amount: Argument}

def options(compute: Maybe<&2, +Sigma<String, _ => String>>) -> Arguments:
  match compute:
    case None{}: []
    case Some{(units, price)}: [Literal{"--compute-unit-limit"}, Literal{units}, Literal{"--compute-unit-price"}, Literal{price}]

def command(i: Intent, p: String, port: String, id: String, hash: String) -> Command:
  match i:
    case Intent{to, n, Bitcoin{rate, cap}}:
      Btc{[Literal{id}, Literal{"--rate"}, Literal{rate}, Literal{cap}, Literal{to}, Scale8{n}]}
    case Intent{to, n, Evm{None{}, tip, price, budget}}:
      Native{[Literal{p}, Literal{port}, Literal{id}, Literal{to}, Quantity{n}, Quantity{tip}, Quantity{price}, Quantity{budget}]}
    case Intent{to, n, Evm{Some{asset}, tip, price, budget}}:
      Token{[Literal{p}, Literal{port}, Literal{id}, Literal{asset}, Literal{to}, Quantity{n}, Quantity{tip}, Quantity{price}, Quantity{budget}]}
    case Intent{to, n, Sol{None{}, cap, b}}:
      Lamports{Literal{p} <> Literal{port} <> Literal{id} <> Literal{to} <> Literal{n} <> Literal{cap} <> Literal{hash} <> options(b)}
    case Intent{to, n, Sol{Some{asset}, cap, b}}:
      Spl{Literal{p} <> Literal{port} <> Literal{id} <> Literal{asset} <> Literal{to} <> Literal{n} <> Literal{cap} <> Literal{hash} <> options(b)}
    case Intent{to, n, Spot{}}: Hyper{to,Scale8{n}}

type Stream is Data:
  Stream{remaining: Nat, reversed: String, lines: Names}

def limit() -> Nat: U32.to_nat(8192)

def reverse(s: String, out: String) -> String:
  match s:
    case SNil{}: out
    case SCon{c, rest}: reverse(rest, SCon{c, out})

def lf(c: Char) -> Bool:
  Chr{code} = c
  U32.is_eq(code, 10)

def advance(end: Bool, c: Char, state: Stream) -> Stream:
  match end state:
    case True{} Stream{_, line, lines}: Stream{limit(), "", reverse(line, "") <> lines}
    case False{} Stream{0n, _, lines}: Stream{0n, "", lines}
    case False{} Stream{1n+k, line, lines}: Stream{k, SCon{c, line}, lines}

def step(state: Stream, +c: Char) -> Stream:
  advance(lf(c), c, state)

def feed(bytes: String, state: Stream) -> Stream:
  match bytes:
    case SNil{}: state
    case SCon{c, rest}: feed(rest, step(state, c))
