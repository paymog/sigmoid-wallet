import Base
import ./mcp-scope.bend as M
import ./identifier.bend as N
import ../hype/amount.bend as Amount

def decimal(+s: String) -> Bool:
  Nat.is_le(String.length(s),78n) && Bool.not(String.is_empty(s)) && Amount.digits(s) && (String.eq(s,"0") || Bool.not(String.starts_with(s,"0")))

def fields(xs: List<&2, M.Value>) -> Bool:
  match xs:
    case []: True{}
    case M.Field{"to", M.Str{+s}} <> t: Nat.is_le(String.length(s),128n) && Bool.not(String.starts_with(s,"-") || String.is_empty(s)) && fields(t)
    case M.Field{"profile", M.Str{_}} <> t: fields(t)
    case M.Field{"kind", M.Str{_}} <> t: fields(t)
    case M.Field{"asset", M.Str{s}} <> t: N.public(s,64n) && fields(t)
    case M.Field{k, M.Str{s}} <> t:
      M.member(k,["amount","rate","fee_cap","priority","max_fee_per_gas","gas_budget","compute_unit_limit","compute_unit_price"]) && decimal(s) && fields(t)
    case _: False{}

def terms(kind: M.Value, asset: M.Value, rate: M.Value, cap: M.Value, tip: M.Value, price: M.Value, budget: M.Value, limit: M.Value, micro: M.Value) -> Maybe<&2, M.Terms>:
  match kind asset rate cap tip price budget limit micro:
    case M.Str{"bitcoin"} M.Absent{} M.Str{r} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Bitcoin{r,c}}
    case M.Str{"evm"} M.Absent{} M.Absent{} M.Absent{} M.Str{p} M.Str{m} M.Str{b} M.Absent{} M.Absent{}: Some{M.Evm{None{},p,m,b}}
    case M.Str{"erc20"} M.Str{a} M.Absent{} M.Absent{} M.Str{p} M.Str{m} M.Str{b} M.Absent{} M.Absent{}: Some{M.Evm{Some{a},p,m,b}}
    case M.Str{"sol"} M.Absent{} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Sol{None{},c,None{}}}
    case M.Str{"sol"} M.Absent{} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Str{u} M.Str{p}: Some{M.Sol{None{},c,Some{(u,p)}}}
    case M.Str{"spl"} M.Str{a} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Sol{Some{a},c,None{}}}
    case M.Str{"spl"} M.Str{a} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Str{u} M.Str{p}: Some{M.Sol{Some{a},c,Some{(u,p)}}}
    case M.Str{"hypercore"} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Spot{}}
    case _ _ _ _ _ _ _ _ _: None{}

def intent(to: M.Value, amount: M.Value, t: Maybe<&2, M.Terms>) -> Maybe<&2, M.Intent>:
  match to amount t:
    case M.Str{dest} M.Str{n} Some{fees}: Some{M.Intent{dest,n,fees}}
    case _ _ _: None{}

def checked(valid: Bool, +xs: List<&2,M.Value>) -> Maybe<&2,M.Intent>:
  match valid:
    case False{}: None{}
    case True{}:
      intent(M.get(xs,"to"), M.get(xs,"amount"), terms(M.get(xs,"kind"), M.get(xs,"asset"), M.get(xs,"rate"), M.get(xs,"fee_cap"), M.get(xs,"priority"), M.get(xs,"max_fee_per_gas"), M.get(xs,"gas_budget"), M.get(xs,"compute_unit_limit"), M.get(xs,"compute_unit_price")))

def parse(args: M.Value) -> Maybe<&2, M.Intent>:
  match args:
    case M.Obj{+xs}: checked(fields(xs),xs)
    case _: None{}
