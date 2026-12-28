import Base

type Methods is Data:
  Send{}
  Typed{}
  Both{}

type Grant is Data:
  Grant{chain: String, account: String, methods: Methods, expiry: U32}

def Names() -> Data:
  List<&2,String>

type Namespace is Data:
  Namespace{chains: Names, accounts: Names, methods: Names, events: Names}

def methods(m: Methods) -> Names:
  match m:
    case Send{}: ["eth_sendTransaction"]
    case Typed{}: ["eth_signTypedData_v4"]
    case Both{}: ["eth_sendTransaction","eth_signTypedData_v4"]

def namespace(g: Grant) -> Namespace:
  Grant{+chain,account,m,_} = g
  Namespace{[chain],[chain ++ ":" ++ account],methods(m),[]}

type State is Data:
  State{ended: Bool, seen: Names}

type Action is Data:
  Tick{now: U32}
  Revoke{}
  Request{now: U32, until: U32, id: String, chain: String, account: String, method: String}

type Decision is Data:
  Decision{accepted: Bool, state: State}

def member(+id: String, xs: Names) -> Bool:
  match xs:
    case []: False{}
    case h <> t: String.eq(id,h) || member(id,t)

def admit(ok: Bool, ended: Bool, id: String, seen: Names) -> Decision:
  match ok:
    case True{}: Decision{True{},State{False{},id <> seen}}
    case False{}: Decision{False{},State{ended,seen}}

def step(g: Grant, s: State, e: Action) -> Decision:
  Grant{network,owner,m,expiry} = g
  State{ended,+ids} = s
  match e:
    case Revoke{}: Decision{False{},State{True{},ids}}
    case Tick{now}: Decision{False{},State{ended || U32.is_le(expiry,now),ids}}
    case Request{+now,until,+id,chain,account,method}:
      +closed = ended || U32.is_le(expiry,now)
      +valid = U32.is_lt(now,until) && String.eq(chain,network) && String.eq(account,owner) && member(method,methods(m))
      admit(Bool.not(closed) && valid && Bool.not(member(id,ids)),closed,id,ids)
