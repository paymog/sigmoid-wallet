import Base
import ../address-proof.bend as AP
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./intent.bend as I
import ./token.bend as T
import ./grant.bend as G
import ./signing-proof.bend as Sign
import ../policy.bend as Policy
import ../wallet/evm-auth-proof.bend as Auth

def both(-A: Data, x: I.Parse(A), y: I.Parse(A), +a: I.Network, +b: I.Network) -> Type:
  match x y:
    case Done{_} Done{_}: {a == b : I.Network}
    case Fail{_} _: Unit
    case Done{_} Fail{_}: Unit

def shared(-A: Data, -B: Data, +a: I.Network, +b: I.Network, +r: I.Parse(A), -f: A -> I.Parse(B), -g: A -> I.Parse(B),
    prove: @+v:A -> both(B, f(v), g(v), a, b)) ->
    both(B, Result.bind(&2, &2, String, A, B, r, f), Result.bind(&2, &2, String, A, B, r, g), a, b):
  match r:
    case Fail{_}: Unit{}
    case Done{v}: prove(v)

def right(-A: Data, a: I.Network, b: I.Network, +x: I.Parse(A), error: String) -> both(A, x, Fail{error}, a, b):
  match x:
    case Done{_}: Unit{}
    case Fail{_}: Unit{}

def keep(-A: Data, +a: I.Network, +b: I.Network, +x: I.Parse(A), +y: I.Parse(A), h: {a == b : I.Network}) -> both(A, x, y, a, b):
  match x y:
    case Done{_} Done{_}: h
    case Fail{_} _: Unit{}
    case Done{_} Fail{_}: Unit{}

def lift(-A: Data, -B: Data, +a: I.Network, +b: I.Network, +x: I.Parse(A), +y: I.Parse(A), f: A -> I.Parse(B), g: A -> I.Parse(B),
    h: both(A, x, y, a, b)) -> both(B, Result.bind(&2, &2, String, A, B, x, f), Result.bind(&2, &2, String, A, B, y, g), a, b):
  match x y:
    case Fail{_} _: Unit{}
    case Done{v} Fail{e}: right(B, a, b, f(v), e)
    case Done{v} Done{w}: keep(B, a, b, f(v), g(w), h)

def recover(id: I.Octets) -> I.Network:
  match id:
    case [170n, 54n, 167n]: I.Sepolia{}
    case [3n, 230n]: I.HyperEVM{}
    case [3n, 231n]: I.HyperEVMMainnet{}
    case [33n, 5n]: I.BaseMainnet{}
    case [1n, 74n, 52n]: I.BaseSepolia{}
    case _: I.Ethereum{}

def invert(+net: I.Network) -> {recover(I.chain(net)) == net : I.Network}:
  match net:
    case I.Ethereum{}: {==}
    case I.Sepolia{}: {==}
    case I.HyperEVM{}: {==}
    case I.HyperEVMMainnet{}: {==}
    case I.BaseMainnet{}: {==}
    case I.BaseSepolia{}: {==}

def unique(+a: I.Network, +b: I.Network, +id: I.Octets, x: {I.equal_bytes(id, I.chain(a)) == True{} : Bool}, y: {I.equal_bytes(id, I.chain(b)) == True{} : Bool}) -> {a == b : I.Network}:
  %invert(a) : {_ == b : I.Network}
  %invert(b) : {recover(I.chain(a)) == _ : I.Network}
  %Auth.exact(id, I.chain(a), x) : {recover(_) == recover(I.chain(b)) : I.Network}
  %Auth.exact(id, I.chain(b), y) : {recover(id) == recover(_) : I.Network}
  {==}

def gate(ok: Bool, +f: I.Field) -> I.Parse(I.Transfer):
  do Result<&2, &2, String, I.Transfer>:
    _ : Unit <- I.check(ok, "Transaction chain ID does not match the network")
    n : I.Field <- I.integer(I.rest(f), 8n)
    I.after_nonce(I.bytes(f), n)

def gates(+a: I.Network, +b: I.Network, +f: I.Field, +x: Bool, +y: Bool,
    l: {I.equal_bytes(I.bytes(f), I.chain(a)) == x : Bool}, r: {I.equal_bytes(I.bytes(f), I.chain(b)) == y : Bool}) ->
    both(I.Transfer, gate(x, f), gate(y, f), a, b):
  match x y:
    case False{} _: Unit{}
    case True{} False{}: right(I.Transfer, a, b, gate(True{}, f), "Transaction chain ID does not match the network")
    case True{} True{}: keep(I.Transfer, a, b, gate(x, f), gate(y, f), unique(a, b, I.bytes(f), l, r))

def decode(+a: I.Network, +b: I.Network, +payload: I.Octets) -> both(I.Transfer, I.decode(payload, a), I.decode(payload, b), a, b):
  shared(I.Field, I.Transfer, a, b, I.integer(payload, 32n), f => I.after_chain(a, f), f => I.after_chain(b, f),
    +f => gates(a, b, f, I.equal_bytes(I.bytes(f), I.chain(a)), I.equal_bytes(I.bytes(f), I.chain(b)), {==}, {==}))

def native(+a: I.Network, +b: I.Network, +raw: I.Octets) -> both(I.Plan, I.prepare(raw, a), I.prepare(raw, b), a, b):
  shared(I.Octets, I.Plan, a, b, I.body(raw), x => I.prepare_body(raw, x, a), x => I.prepare_body(raw, x, b), +x =>
    lift(I.Transfer, I.Plan, a, b, I.decode(x, a), I.decode(x, b), t => Done{I.Plan{raw, x, a, t}}, t => Done{I.Plan{raw, x, b, t}}, decode(a, b, x)))

def token(~accept: I.Octets -> @+p:T.Payment -> I.Parse(T.Payment), +a: I.Network, +b: I.Network, +raw: I.Octets, +x: I.Octets) ->
    both(T.Payment, T.body(~accept, raw, a, x), T.body(~accept, raw, b, x), a, b):
  +payload = T.prefix(x, Sign.cut(x))
  shared(Unit, T.Payment, a, b, I.check(Sign.supported(x), "Invalid ERC-20 payload length"),
    _ => T.fields_at(~accept, raw, a, x, Sign.cut(x)), _ => T.fields_at(~accept, raw, b, x, Sign.cut(x)), _ =>
      lift(I.Transfer, T.Payment, a, b, I.decode(payload, a), I.decode(payload, b), t => accept(raw, Sign.payment(t, a, x)), t => accept(raw, Sign.payment(t, b, x)), decode(a, b, payload)))

def frame(scope: String, signer: String, text: String) -> String:
  Policy.frame(Policy.Request{scope, signer, text})

# String.eq checks length first. Stop at the first different character, before any unbounded suffix.
def same(x: String, y: String) -> Bool:
  match x y:
    case SNil{} SNil{}: True{}
    case SCon{Chr{a}, xs} SCon{Chr{b}, ys}: U32.is_eq(a, b) && same(xs, ys)
    case _ _: False{}

def reflexive(+s: String) -> {same(s, s) == True{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{+c}, +rest}:
      %Equal.sym(Bool, U32.is_eq(c, c), Nat.is_eq(U32.to_nat(c), U32.to_nat(c)), L.u32_is_eq_nat(c, c)) : {Bool.and(_, same(rest, rest)) == True{} : Bool}
      %N.is_eq_refl_sym(U32.to_nat(c)) : {Bool.and(_, same(rest, rest)) == True{} : Bool}
      reflexive(rest)

def apart(+x: String, +y: String, different: {same(x, y) == False{} : Bool}, eq: {x == y : String}) -> Empty:
  +yes : {same(x, y) == True{} : Bool} = (%eq : {same(x, _) == True{} : Bool}; reflexive(x))
  AP.impossible(Empty, (%different : {_ == True{} : Bool}; yes))

def distinct(equal: Bool, +a: I.Network, +b: I.Network, +signer: String, +text: String, +contract: String) -> Type:
  match equal:
    case True{}: {a == b : I.Network}
    case False{}:
      {same(frame(I.scope(a), signer, text), frame(I.scope(b), signer, text)) == False{} : Bool} &
      {same(frame(T.scope(a), signer, text), frame(T.scope(b), signer, text)) == False{} : Bool} &
      {same(frame(G.scope(a), signer, text), frame(G.scope(b), signer, text)) == False{} : Bool} &
      {same(I.spending(a), I.spending(b)) == False{} : Bool} &
      {same(I.spending(a) ++ ":native", I.spending(b) ++ ":native") == False{} : Bool} &
      {same(I.spending(a) ++ ":erc20:" ++ contract, I.spending(b) ++ ":erc20:" ++ contract) == False{} : Bool}

def logical(equal: Bool, +a: I.Network, +b: I.Network, +signer: String, +text: String, +contract: String) -> Type:
  match equal:
    case True{}: {a == b : I.Network}
    case False{}:
      ({frame(I.scope(a), signer, text) == frame(I.scope(b), signer, text) : String} -> Empty) &
      ({frame(T.scope(a), signer, text) == frame(T.scope(b), signer, text) : String} -> Empty) &
      ({frame(G.scope(a), signer, text) == frame(G.scope(b), signer, text) : String} -> Empty) &
      ({I.spending(a) == I.spending(b) : String} -> Empty) &
      ({I.spending(a) ++ ":native" == I.spending(b) ++ ":native" : String} -> Empty) &
      ({I.spending(a) ++ ":erc20:" ++ contract == I.spending(b) ++ ":erc20:" ++ contract : String} -> Empty)

def inequalities(+equal: Bool, +a: I.Network, +b: I.Network, +signer: String, +text: String, +contract: String,
    h: distinct(equal, a, b, signer, text, contract)) -> logical(equal, a, b, signer, text, contract):
  match equal:
    case True{}: h
    case False{}:
      (native, token, grant, spend, value, asset) = h
      (apart(frame(I.scope(a), signer, text), frame(I.scope(b), signer, text), native),
       apart(frame(T.scope(a), signer, text), frame(T.scope(b), signer, text), token),
       apart(frame(G.scope(a), signer, text), frame(G.scope(b), signer, text), grant),
       apart(I.spending(a), I.spending(b), spend),
       apart(I.spending(a) ++ ":native", I.spending(b) ++ ":native", value),
       apart(I.spending(a) ++ ":erc20:" ++ contract, I.spending(b) ++ ":erc20:" ++ contract, asset))

def domains(+a: I.Network, +b: I.Network, signer: String, text: String, contract: String) -> Type:
  {String.eq(I.scope(a), T.scope(b)) == False{} : Bool} &
  {String.eq(I.scope(a), G.scope(b)) == False{} : Bool} &
  {String.eq(T.scope(a), G.scope(b)) == False{} : Bool} &
  distinct(I.equal_bytes(I.chain(a), I.chain(b)), a, b, signer, text, contract)

def different(+a: I.Network, +b: I.Network, +signer: String, +text: String, +contract: String) -> domains(a, b, signer, text, contract):
  match a b:
    case I.Ethereum{} I.Ethereum{}: ({==}, {==}, {==}, {==})
    case I.Ethereum{} I.Sepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Ethereum{} I.HyperEVM{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Ethereum{} I.HyperEVMMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Ethereum{} I.BaseMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Ethereum{} I.BaseSepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Sepolia{} I.Ethereum{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Sepolia{} I.Sepolia{}: ({==}, {==}, {==}, {==})
    case I.Sepolia{} I.HyperEVM{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Sepolia{} I.HyperEVMMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Sepolia{} I.BaseMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.Sepolia{} I.BaseSepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVM{} I.Ethereum{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVM{} I.Sepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVM{} I.HyperEVM{}: ({==}, {==}, {==}, {==})
    case I.HyperEVM{} I.HyperEVMMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVM{} I.BaseMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVM{} I.BaseSepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVMMainnet{} I.Ethereum{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVMMainnet{} I.Sepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVMMainnet{} I.HyperEVM{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVMMainnet{} I.HyperEVMMainnet{}: ({==}, {==}, {==}, {==})
    case I.HyperEVMMainnet{} I.BaseMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.HyperEVMMainnet{} I.BaseSepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseMainnet{} I.Ethereum{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseMainnet{} I.Sepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseMainnet{} I.HyperEVM{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseMainnet{} I.HyperEVMMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseMainnet{} I.BaseMainnet{}: ({==}, {==}, {==}, {==})
    case I.BaseMainnet{} I.BaseSepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseSepolia{} I.Ethereum{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseSepolia{} I.Sepolia{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseSepolia{} I.HyperEVM{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseSepolia{} I.HyperEVMMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseSepolia{} I.BaseMainnet{}: ({==}, {==}, {==}, ({==}, {==}, {==}, {==}, {==}, {==}))
    case I.BaseSepolia{} I.BaseSepolia{}: ({==}, {==}, {==}, {==})

def expose(+a: I.Network, +b: I.Network, +signer: String, +text: String, +contract: String,
    h: domains(a, b, signer, text, contract)) ->
    {String.eq(I.scope(a), T.scope(b)) == False{} : Bool} &
    {String.eq(I.scope(a), G.scope(b)) == False{} : Bool} &
    {String.eq(T.scope(a), G.scope(b)) == False{} : Bool} &
    logical(I.equal_bytes(I.chain(a), I.chain(b)), a, b, signer, text, contract):
  (x, y, z, diff) = h
  (x, y, z, inequalities(I.equal_bytes(I.chain(a), I.chain(b)), a, b, signer, text, contract, diff))

# 8453 prefixes 84532: comparing decimal prefixes without a field boundary is unsafe.
law separation:
  for +a: I.Network
  for +b: I.Network
  for +raw: I.Octets
  for +signer: String
  for +text: String
  for +contract: String
  both(I.Plan, I.prepare(raw, a), I.prepare(raw, b), a, b) &
  both(T.Payment, T.prepare(raw, a), T.prepare(raw, b), a, b) &
  both(T.Payment, G.prepare(raw, a), G.prepare(raw, b), a, b) &
  {String.eq(I.scope(a), T.scope(b)) == False{} : Bool} &
  {String.eq(I.scope(a), G.scope(b)) == False{} : Bool} &
  {String.eq(T.scope(a), G.scope(b)) == False{} : Bool} &
  logical(I.equal_bytes(I.chain(a), I.chain(b)), a, b, signer, text, contract)

def separation(a, b, raw, signer, text, contract):
  (native(a, b, raw),
   shared(I.Octets, T.Payment, a, b, I.body(raw), x => T.body(~T.admit, raw, a, x), x => T.body(~T.admit, raw, b, x), token(~T.admit, a, b, raw)),
   shared(I.Octets, T.Payment, a, b, I.body(raw), x => T.body(~G.admit, raw, a, x), x => T.body(~G.admit, raw, b, x), token(~G.admit, a, b, raw)),
   expose(a, b, signer, text, contract, different(a, b, signer, text, contract)))
