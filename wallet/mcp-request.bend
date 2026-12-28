import Base
import ./mcp-scope.bend as M
import ./identifier.bend as N

type Route is Data:
  Read{}
  Missing{}
  Write{profile: String, endpoint: M.Endpoint}

def grant(valid: Bool, read: Bool, write: Bool, node: Maybe<&2,M.Endpoint>, p: String) -> Route:
  match valid read write node:
    case True{} True{} True{} Some{e}: Write{p,e}
    case _ _ _ _: Missing{}

def access(profile: M.Value, reads: M.Names, writes: M.Names, nodes: M.Nodes) -> Route:
  match profile:
    case M.Str{+p}: grant(N.public(p,32n),M.member(p,reads),M.member(p,writes),M.node(p,nodes),p)
    case _: Missing{}

def select(prepare: Bool, args: M.Value, reads: M.Names, writes: M.Names, nodes: M.Nodes) -> Route:
  match prepare:
    case True{}: access(M.field(args,"profile"),reads,writes,nodes)
    case False{}: Read{}

def route(name: M.Value, args: M.Value, reads: M.Names, writes: M.Names, nodes: M.Nodes) -> Route:
  match name:
    case M.Str{s}: select(String.eq(s,"prepare_payment"),args,reads,writes,nodes)
    case _: Read{}

# Unary length framing interleaved with the characters, so delimiters are valid data.
def frame(s: String, tail: String) -> String:
  match s:
    case SNil{}: SCon{'-',tail}
    case SCon{c,t}: SCon{'+',SCon{c,frame(t,tail)}}

def fields(i: M.Intent) -> M.Names:
  match i:
    case M.Intent{t,n,M.Bitcoin{r,c}}: ["btc",t,n,r,c]
    case M.Intent{t,n,M.Spot{}}: ["spot",t,n]
    case M.Intent{t,n,M.Evm{None{},p,m,b}}: ["evm",t,n,p,m,b]
    case M.Intent{t,n,M.Evm{Some{a},p,m,b}}: ["erc20",t,n,a,p,m,b]
    case M.Intent{t,n,M.Sol{None{},c,None{}}}: ["sol",t,n,c]
    case M.Intent{t,n,M.Sol{Some{a},c,None{}}}: ["spl",t,n,a,c]
    case M.Intent{t,n,M.Sol{None{},c,Some{(u,p)}}}: ["sol",t,n,c,u,p]
    case M.Intent{t,n,M.Sol{Some{a},c,Some{(u,p)}}}: ["spl",t,n,a,c,u,p]

def pack(xs: M.Names) -> String:
  match xs:
    case []: ""
    case h <> t: frame(h,pack(t))

def encode(i: M.Intent) -> String: pack(fields(i))

type Binding is Data:
  Binding{intent: String, plan: String}

type Action is Data:
  Create{}
  Return{plan: String}
  Refuse{}

def decide(previous: Maybe<&2,Binding>, intent: M.Intent) -> Action:
  match previous:
    case None{}: Create{}
    case Some{Binding{text,id}}: Bool.pick(Action,String.eq(text,encode(intent)),Return{id},Refuse{})
