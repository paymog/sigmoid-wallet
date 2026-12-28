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
  Status{}
  Unknown{}

type Shape is Data:
  Empty{}
  Single{}
  Pair{}
  Extra{}

type Call is Data:
  Listing{grant: Names}
  Account{profile: String, read: Read}
  Payment{profile: String, id: String}

type Decision is Data:
  Allow{call: Call}
  Invalid{}
  Missing{}

def known(name: Value) -> ReadTool:
  match name:
    case Str{"profiles"}: Profiles{}
    case Str{"balance"}: Snapshot{Funds{}}
    case Str{"history"}: Snapshot{Activity{}}
    case Str{"addresses"}: Snapshot{Receive{}}
    case Str{"status"}: Status{}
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

def payment(who: Access, id: String) -> Decision:
  match who:
    case Granted{p}: Allow{Payment{p, id}}
    case Denied{}: Missing{}
    case Malformed{}: Invalid{}

def dispatch(tool: ReadTool, shape: Shape, id: Value, who: Access, grant: Names) -> Decision:
  match tool shape id:
    case Profiles{} Empty{} _: Allow{Listing{grant}}
    case Snapshot{read} Single{} _: account(who, read)
    case Status{} Pair{} Str{+plan}: Bool.pick(Decision, N.public(plan, 64n), payment(who, plan), Invalid{})
    case _ _ _: Invalid{}

def call(name: Value, +values: Value, +grant: Names) -> Decision:
  dispatch(known(name), args(values), field(values, "plan"), scope(field(values, "profile"), grant), grant)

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
