import Base
import ./mcp-scope.bend as M
import ./mcp-request.bend as R
import ./identifier.bend as N
import bend-mathlib@0.8.0.0/string.bend as S

# Joining fields loses boundaries: ("a:b","c") and ("a","b:c"). Empty assets differ from absent ones.
# The length prefix also preserves literal + and - characters.
law injective:
  for +a: M.Intent
  for +b: M.Intent
  for h: {R.encode(a) == R.encode(b) : String}
  {a == b : M.Intent}

# A change in just the compute price or budget must not replay the old plan.
law identity:
  for +a: M.Intent
  for +b: M.Intent
  for +id: String
  {R.decide(None{},a) == R.Create{} : R.Action} &
  {R.decide(Some{R.Binding{R.encode(a),id}},a) == R.Return{id} : R.Action} &
  ({a != b : M.Intent} -> {R.decide(Some{R.Binding{R.encode(a),id}},b) == R.Refuse{} : R.Action})

def authorized(+name: M.Value, args: M.Value, reads: M.Names, writes: M.Names, nodes: M.Nodes, route: R.Route) -> Type:
  match route:
    case R.Write{+p,e}:
      {name == M.Str{"prepare_payment"} : M.Value} & {M.field(args,"profile") == M.Str{p} : M.Value} &
      {M.member(p,reads) == True{} : Bool} & {M.member(p,writes) == True{} : Bool} &
      {M.node(p,nodes) == Some{e} : Maybe<&2,M.Endpoint>}
    case _: Unit

# A read grant for alice and write or node grant for bob do not compose.
law capability:
  for +name: M.Value
  for +args: M.Value
  for +reads: M.Names
  for +writes: M.Names
  for +nodes: M.Nodes
  authorized(name,args,reads,writes,nodes,R.route(name,args,reads,writes,nodes))

law admitted:
  for +args: M.Value
  for +p: String
  for +reads: M.Names
  for +writes: M.Names
  for +nodes: M.Nodes
  for +e: M.Endpoint
  for field: {M.field(args,"profile") == M.Str{p} : M.Value}
  for valid: {N.public(p,32n) == True{} : Bool}
  for read: {M.member(p,reads) == True{} : Bool}
  for write: {M.member(p,writes) == True{} : Bool}
  for endpoint: {M.node(p,nodes) == Some{e} : Maybe<&2,M.Endpoint>}
  {R.route(M.Str{"prepare_payment"},args,reads,writes,nodes) == R.Write{p,e} : R.Route}

def push(c: Char, xs: M.Names) -> M.Names:
  match xs:
    case []: []
    case h <> t: SCon{c,h} <> t

def unpack(s: String) -> M.Names:
  match s:
    case SCon{'-',t}: "" <> unpack(t)
    case SCon{'+',SCon{c,t}}: push(c,unpack(t))
    case _: []

def framed(+s: String, +tail: String) -> {unpack(R.frame(s,tail)) == s <> unpack(tail) : M.Names}:
  match s:
    case SNil{}: {==}
    case SCon{+c,+t}: Equal.cong(M.Names,M.Names,x => push(c,x),unpack(R.frame(t,tail)),t <> unpack(tail),framed(t,tail))

def packed(+xs: M.Names) -> {unpack(R.pack(xs)) == xs : M.Names}:
  match xs:
    case []: {==}
    case +h <> +t:
      %packed(t) : {unpack(R.pack(h <> t)) == h <> _ : M.Names}
      framed(h,R.pack(t))

def recover(xs: M.Names) -> M.Intent:
  match xs:
    case ["btc",t,n,r,c]: M.Intent{t,n,M.Bitcoin{r,c}}
    case ["spot",t,n]: M.Intent{t,n,M.Spot{}}
    case ["evm",t,n,p,m,b]: M.Intent{t,n,M.Evm{None{},p,m,b}}
    case ["erc20",t,n,a,p,m,b]: M.Intent{t,n,M.Evm{Some{a},p,m,b}}
    case ["sol",t,n,c]: M.Intent{t,n,M.Sol{None{},c,None{}}}
    case ["spl",t,n,a,c]: M.Intent{t,n,M.Sol{Some{a},c,None{}}}
    case ["sol",t,n,c,u,p]: M.Intent{t,n,M.Sol{None{},c,Some{(u,p)}}}
    case ["spl",t,n,a,c,u,p]: M.Intent{t,n,M.Sol{Some{a},c,Some{(u,p)}}}
    case _: M.Intent{"","",M.Spot{}}

def recovered(+i: M.Intent) -> {recover(R.fields(i)) == i : M.Intent}:
  match i:
    case M.Intent{t,n,M.Bitcoin{r,c}}: {==}
    case M.Intent{t,n,M.Spot{}}: {==}
    case M.Intent{t,n,M.Evm{None{},p,m,b}}: {==}
    case M.Intent{t,n,M.Evm{Some{a},p,m,b}}: {==}
    case M.Intent{t,n,M.Sol{None{},c,None{}}}: {==}
    case M.Intent{t,n,M.Sol{Some{a},c,None{}}}: {==}
    case M.Intent{t,n,M.Sol{None{},c,Some{(u,p)}}}: {==}
    case M.Intent{t,n,M.Sol{Some{a},c,Some{(u,p)}}}: {==}

def decoded(+i: M.Intent) -> {recover(unpack(R.encode(i))) == i : M.Intent}:
  %Equal.sym(M.Names,unpack(R.encode(i)),R.fields(i),packed(R.fields(i))) : {recover(_) == i : M.Intent}
  recovered(i)

def injective(a,b,h):
  %decoded(a) : {_ == b : M.Intent}
  %Equal.sym(String,R.encode(a),R.encode(b),h) : {recover(unpack(_)) == b : M.Intent}
  decoded(b)

def absurd(+id: String, bad: Empty) -> {R.Return{id} == R.Refuse{} : R.Action}:
  match bad:
def different(+same: Bool, +a: M.Intent, +b: M.Intent, id: String, h: {String.eq(R.encode(a),R.encode(b)) == same : Bool}, ne: {a != b : M.Intent}) ->
    {Bool.pick(R.Action,same,R.Return{id},R.Refuse{}) == R.Refuse{} : R.Action}:
  match same:
    case False{}: {==}
    case True{}:
      absurd(id,ne(injective(a,b,S.eq_of_eq_true(R.encode(a),R.encode(b),h))))

def identity(a,b,id):
  ({==},Equal.cong(Bool,R.Action,v => Bool.pick(R.Action,v,R.Return{id},R.Refuse{}),String.eq(R.encode(a),R.encode(a)),True{},S.eq_refl(R.encode(a))),
   ne => different(String.eq(R.encode(a),R.encode(b)),a,b,id,{==},ne))

def granted(+valid: Bool,+read: Bool,+write: Bool,+node: Maybe<&2,M.Endpoint>,+p: String,+args: M.Value,+reads: M.Names,+writes: M.Names,+nodes: M.Nodes,
    field: {M.field(args,"profile") == M.Str{p} : M.Value}, a: {M.member(p,reads) == read : Bool}, b: {M.member(p,writes) == write : Bool}, c: {M.node(p,nodes) == node : Maybe<&2,M.Endpoint>}) ->
    authorized(M.Str{"prepare_payment"},args,reads,writes,nodes,R.grant(valid,read,write,node,p)):
  match valid read write node:
    case False{} _ _ _: Unit{}
    case True{} False{} _ _: Unit{}
    case True{} True{} False{} _: Unit{}
    case True{} True{} True{} None{}: Unit{}
    case True{} True{} True{} Some{_}: ({==},field,a,b,c)

def access(+profile: M.Value,+args: M.Value,+reads: M.Names,+writes: M.Names,+nodes: M.Nodes,field: {M.field(args,"profile") == profile : M.Value}) ->
    authorized(M.Str{"prepare_payment"},args,reads,writes,nodes,R.access(profile,reads,writes,nodes)):
  match profile:
    case M.Str{+p}: granted(N.public(p,32n),M.member(p,reads),M.member(p,writes),M.node(p,nodes),p,args,reads,writes,nodes,field,{==},{==},{==})
    case M.Num{_}: Unit{}
    case M.Obj{_}: Unit{}
    case M.Field{_,_}: Unit{}
    case M.Absent{}: Unit{}
    case M.Other{}: Unit{}

def selected(+yes: Bool,+s: String,+args: M.Value,+reads: M.Names,+writes: M.Names,+nodes: M.Nodes,h: {String.eq(s,"prepare_payment") == yes : Bool}) ->
    authorized(M.Str{s},args,reads,writes,nodes,R.select(yes,args,reads,writes,nodes)):
  match yes:
    case False{}: Unit{}
    case True{}:
      %Equal.sym(String,s,"prepare_payment",S.eq_of_eq_true(s,"prepare_payment",h)) : authorized(M.Str{_},args,reads,writes,nodes,R.access(M.field(args,"profile"),reads,writes,nodes))
      access(M.field(args,"profile"),args,reads,writes,nodes,{==})

def capability(name,args,reads,writes,nodes):
  match name:
    case M.Str{+s}: selected(String.eq(s,"prepare_payment"),s,args,reads,writes,nodes,{==})
    case M.Num{_}: Unit{}
    case M.Obj{_}: Unit{}
    case M.Field{_,_}: Unit{}
    case M.Absent{}: Unit{}
    case M.Other{}: Unit{}

def admitted(args,p,reads,writes,nodes,e,field,valid,read,write,endpoint):
  %Equal.sym(M.Value,M.field(args,"profile"),M.Str{p},field) : {R.access(_,reads,writes,nodes) == R.Write{p,e} : R.Route}
  %Equal.sym(Bool,N.public(p,32n),True{},valid) : {R.grant(_,M.member(p,reads),M.member(p,writes),M.node(p,nodes),p) == R.Write{p,e} : R.Route}
  %Equal.sym(Bool,M.member(p,reads),True{},read) : {R.grant(True{},_,M.member(p,writes),M.node(p,nodes),p) == R.Write{p,e} : R.Route}
  %Equal.sym(Bool,M.member(p,writes),True{},write) : {R.grant(True{},True{},_,M.node(p,nodes),p) == R.Write{p,e} : R.Route}
  Equal.cong(Maybe<&2,M.Endpoint>,R.Route,n => R.grant(True{},True{},True{},n,p),M.node(p,nodes),Some{e},endpoint)
