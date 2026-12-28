import Base
import ./mcp-scope.bend as M
import ./identifier.bend as N
import ../hype/amount.bend as Amount

def decimal(+s: String) -> Bool:
  Nat.is_le(String.length(s),78n) && Bool.not(String.is_empty(s)) && Amount.digits(s) && (String.eq(s,"0") || Bool.not(String.starts_with(s,"0")))

def valid(+k: String, +s: String) -> Bool:
  String.eq(k,"profile") || String.eq(k,"kind") ||
  (String.eq(k,"to") && Nat.is_le(String.length(s),128n) && Bool.not(String.starts_with(s,"-") || String.is_empty(s))) ||
  (String.eq(k,"asset") && N.public(s,64n)) ||
  (M.member(k,["amount","rate","fee_cap","priority","max_fee_per_gas","gas_budget","compute_unit_limit","compute_unit_price"]) && decimal(s))

def fields(xs: List<&2, M.Value>) -> Bool:
  match xs:
    case []: True{}
    case M.Field{k,M.Str{s}} <> t: valid(k,s) && fields(t)
    case _: False{}

type KindName is Data:
  Bitcoin{}
  Evm{}
  Erc20{}
  Sol{}
  Spl{}
  Hypercore{}
  UnknownKindName{}

def kindname(+s: String) -> KindName:
  Bool.pick(KindName,String.eq(s,"bitcoin"),Bitcoin{},
  Bool.pick(KindName,String.eq(s,"evm"),Evm{},
  Bool.pick(KindName,String.eq(s,"erc20"),Erc20{},
  Bool.pick(KindName,String.eq(s,"sol"),Sol{},
  Bool.pick(KindName,String.eq(s,"spl"),Spl{},
  Bool.pick(KindName,String.eq(s,"hypercore"),Hypercore{},UnknownKindName{}))))))

def kind(value: M.Value) -> KindName:
  match value:
    case M.Str{s}: kindname(s)
    case _: UnknownKindName{}

def terms(kind: KindName, asset: M.Value, rate: M.Value, cap: M.Value, tip: M.Value, price: M.Value, budget: M.Value, limit: M.Value, micro: M.Value) -> Maybe<&2, M.Terms>:
  match kind asset rate cap tip price budget limit micro:
    case Bitcoin{} M.Absent{} M.Str{r} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Bitcoin{r,c}}
    case Evm{} M.Absent{} M.Absent{} M.Absent{} M.Str{p} M.Str{m} M.Str{b} M.Absent{} M.Absent{}: Some{M.Evm{None{},p,m,b}}
    case Erc20{} M.Str{a} M.Absent{} M.Absent{} M.Str{p} M.Str{m} M.Str{b} M.Absent{} M.Absent{}: Some{M.Evm{Some{a},p,m,b}}
    case Sol{} M.Absent{} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Sol{None{},c,None{}}}
    case Sol{} M.Absent{} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Str{u} M.Str{p}: Some{M.Sol{None{},c,Some{(u,p)}}}
    case Spl{} M.Str{a} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Sol{Some{a},c,None{}}}
    case Spl{} M.Str{a} M.Absent{} M.Str{c} M.Absent{} M.Absent{} M.Absent{} M.Str{u} M.Str{p}: Some{M.Sol{Some{a},c,Some{(u,p)}}}
    case Hypercore{} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{} M.Absent{}: Some{M.Spot{}}
    case _ _ _ _ _ _ _ _ _: None{}

def intent(to: M.Value, amount: M.Value, t: Maybe<&2, M.Terms>) -> Maybe<&2, M.Intent>:
  match to amount t:
    case M.Str{dest} M.Str{n} Some{fees}: Some{M.Intent{dest,n,fees}}
    case _ _ _: None{}

def checked(valid: Bool, +xs: List<&2,M.Value>) -> Maybe<&2,M.Intent>:
  match valid:
    case False{}: None{}
    case True{}:
      intent(M.get(xs,"to"), M.get(xs,"amount"), terms(kind(M.get(xs,"kind")), M.get(xs,"asset"), M.get(xs,"rate"), M.get(xs,"fee_cap"), M.get(xs,"priority"), M.get(xs,"max_fee_per_gas"), M.get(xs,"gas_budget"), M.get(xs,"compute_unit_limit"), M.get(xs,"compute_unit_price")))

def parse(args: M.Value) -> Maybe<&2, M.Intent>:
  match args:
    case M.Obj{+xs}: checked(fields(xs),xs)
    case _: None{}

def without_request(xs: List<&2,M.Value>) -> List<&2,M.Value>:
  match xs:
    case []: []
    case M.Field{+k,v} <> +t: Bool.pick(List<&2,M.Value>,String.eq(k,"request"),t,M.Field{k,v} <> without_request(t))
    case _: [M.Other{}]

def payment(key: M.Value, args: M.Value) -> Maybe<&2,+Sigma<String,_ => M.Intent>>:
  match key args:
    case M.Str{+k} M.Obj{xs}:
      do Maybe<&2,+Sigma<String,_ => M.Intent>>:
        i : M.Intent <- parse(M.Obj{without_request(xs)})
        Bool.pick(Maybe<&2,+Sigma<String,_ => M.Intent>>,N.public(k,64n),Some{(k,i)},None{})
    case _ _: None{}
