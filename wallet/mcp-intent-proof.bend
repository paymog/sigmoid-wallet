import Base
import ./mcp-args.bend as A
import ./mcp-scope.bend as M

def field(k: String,v: String) -> M.Value: M.Field{k,M.Str{v}}

def compute(b: Maybe<&2,+Sigma<String,_ => String>>) -> List<&2,M.Value>:
  match b:
    case None{}: []
    case Some{(u,p)}: [field("compute_unit_limit",u),field("compute_unit_price",p)]

def limits(t: M.Terms) -> List<&2,M.Value>:
  match t:
    case M.Bitcoin{r,c}: [field("kind","bitcoin"),field("rate",r),field("fee_cap",c)]
    case M.Spot{}: [field("kind","hypercore")]
    case M.Evm{None{},p,m,b}: [field("kind","evm"),field("priority",p),field("max_fee_per_gas",m),field("gas_budget",b)]
    case M.Evm{Some{a},p,m,b}: [field("kind","erc20"),field("asset",a),field("priority",p),field("max_fee_per_gas",m),field("gas_budget",b)]
    case M.Sol{None{},c,b}: field("kind","sol") <> field("fee_cap",c) <> compute(b)
    case M.Sol{Some{a},c,b}: field("kind","spl") <> field("asset",a) <> field("fee_cap",c) <> compute(b)

def arguments(p: String,i: M.Intent) -> List<&2,M.Value>:
  M.Intent{to,n,t} = i
  field("profile",p) <> field("to",to) <> field("amount",n) <> limits(t)

# A JSON number cannot preserve every 256-bit amount. Accept exact decimal strings only.
law intent:
  for +profile: String
  for +i: M.Intent
  for valid: {A.fields(arguments(profile,i)) == True{} : Bool}
  {A.parse(M.Obj{arguments(profile,i)}) == Some{i} : Maybe<&2,M.Intent>}

def decode(+profile: String,+i: M.Intent) -> {A.checked(True{},arguments(profile,i)) == Some{i} : Maybe<&2,M.Intent>}:
  match i:
    case M.Intent{_,_,M.Bitcoin{_,_}}: {==}
    case M.Intent{_,_,M.Spot{}}: {==}
    case M.Intent{_,_,M.Evm{None{},_,_,_}}: {==}
    case M.Intent{_,_,M.Evm{Some{_},_,_,_}}: {==}
    case M.Intent{_,_,M.Sol{None{},_,None{}}}: {==}
    case M.Intent{_,_,M.Sol{Some{_},_,None{}}}: {==}
    case M.Intent{_,_,M.Sol{None{},_,Some{(_,_)}}}: {==}
    case M.Intent{_,_,M.Sol{Some{_},_,Some{(_,_)}}}: {==}

def validated(+xs: List<&2,M.Value>, ok: {A.fields(xs) == True{} : Bool}) ->
    {A.parse(M.Obj{xs}) == A.checked(True{},xs) : Maybe<&2,M.Intent>}:
  Equal.cong(Bool,Maybe<&2,M.Intent>,v => A.checked(v,xs),A.fields(xs),True{},ok)

def intent(profile,i,valid):
  +xs = arguments(profile,i)
  Equal.trans(Maybe<&2,M.Intent>,A.parse(M.Obj{xs}),A.checked(True{},xs),Some{i},validated(xs,valid),decode(profile,i))
