import Base
import ./intent.bend as I
import ./token.bend as T
import ./token-proof.bend as Token
import ./LAWS.bend as L
import ./parse-proof.bend as P
import ../wallet/evm-auth-proof.bend as Auth

def on_success(-A: Data, -B: Data, +r: I.Parse(A), -f: A -> I.Parse(B), -Q: B -> Type, prove: @+x:A -> P.OnDone(B, f(x), Q)) -> P.OnDone(B, Result.bind(&2, &2, String, A, B, r, f), Q):
  match r:
    case Fail{_}:
      Unit{}
    case Done{x}:
      prove(x)

def agreed(~hex: I.Octets -> String, +raw: I.Octets, +sig: I.Octets, +p: T.Payment) -> Type:
  {raw == T.raw(p) : I.Octets} & Token.agreement(~hex, p, raw, sig)

def admit(~hex: I.Octets -> String, +raw: I.Octets, +sig: I.Octets, +p: T.Payment, +ok: Bool, +h: {T.canonical(raw, p) == ok : Bool}) ->
  P.OnDone(T.Payment, Result.bind(&2, &2, String, Unit, T.Payment, I.check(ok, "Expected canonical ERC-20 transfer with zero native value"), _ => Done{p}), q => agreed(~hex, raw, sig, q)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      (Auth.exact(raw, T.raw(p), h), Token.review_matches_transfer(~hex, raw, p, sig, h))

def token_body(~hex: I.Octets -> String, +raw: I.Octets, +net: I.Network, +sig: I.Octets, +payload: I.Octets) ->
  P.OnDone(T.Payment, T.body(~T.admit, raw, net, payload), p => agreed(~hex, raw, sig, p)):
  +size = List.length(&2, Nat, payload)
  +offset = Nat.sub(size, 71n)
  +tail = List.drop(&2, Nat, payload, offset)
  P.guarded(T.Payment, p => agreed(~hex, raw, sig, p), Nat.is_le(71n, size) && Nat.is_le(size, 188n), "Invalid ERC-20 payload length", T.fields_at(~T.admit, raw, net, payload, offset), _ =>
    on_success(I.Transfer, T.Payment, I.decode(T.prefix(payload, offset), net), t => T.admit(raw, T.unpack(t, net, tail)), p => agreed(~hex, raw, sig, p),
      +t => admit(~hex, raw, sig, T.unpack(t, net, tail), T.canonical(raw, T.unpack(t, net, tail)), {==})))

law signing_payloads:
  for ~hex: I.Octets -> String
  for +raw: I.Octets
  for +net: I.Network
  for +sig: I.Octets
  L.accepted(raw, net, sig, hex, I.prepare(raw, net)) &
  P.OnDone(T.Payment, T.prepare(raw, net), p => agreed(~hex, raw, sig, p))

def signing_payloads(hex, raw, net, sig):
  (L.review_matches_preimage(raw, net, sig, hex),
   on_success(I.Octets, T.Payment, I.body(raw), payload => T.body(~T.admit, raw, net, payload), p => agreed(~hex, raw, sig, p), +payload => token_body(~hex, raw, net, sig, payload)))

law native_success:
  for +raw: I.Octets
  for +net: I.Network
  for +payload: I.Octets
  for +t: I.Transfer
  for framed: {I.body(raw) == Done{payload} : I.Parse(I.Octets)}
  for decoded: {I.decode(payload, net) == Done{t} : I.Parse(I.Transfer)}
  {I.prepare(raw, net) == Done{I.Plan{raw, payload, net, t}} : I.Parse(I.Plan)}

def native_success(raw, net, payload, t, framed, decoded):
  +p : I.Plan = I.Plan{raw, payload, net, t}
  %Equal.sym(I.Parse(I.Octets), I.body(raw), Done{payload}, framed) :
    {Result.bind(&2, &2, String, I.Octets, I.Plan, _, b => I.prepare_body(raw, b, net)) == Done{p} : I.Parse(I.Plan)}
  %Equal.sym(I.Parse(I.Transfer), I.decode(payload, net), Done{t}, decoded) :
    {Result.bind(&2, &2, String, I.Transfer, I.Plan, _, x => Done{I.Plan{raw, payload, net, x}}) == Done{p} : I.Parse(I.Plan)}
  {==}

def supported(+b: I.Octets) -> Bool:
  +n = List.length(&2, Nat, b)
  Nat.is_le(71n, n) && Nat.is_le(n, 188n)

def cut(b: I.Octets) -> Nat:
  Nat.sub(List.length(&2, Nat, b), 71n)

def payment(t: I.Transfer, net: I.Network, +b: I.Octets) -> T.Payment:
  T.unpack(t, net, List.drop(&2, Nat, b, cut(b)))

law token_success:
  for +raw: I.Octets
  for +net: I.Network
  for +b: I.Octets
  for +t: I.Transfer
  for framed: {I.body(raw) == Done{b} : I.Parse(I.Octets)}
  for size: {supported(b) == True{} : Bool}
  for decoded: {I.decode(T.prefix(b, cut(b)), net) == Done{t} : I.Parse(I.Transfer)}
  for wire: {raw == T.raw(payment(t, net, b)) : I.Octets}
  {T.prepare(raw, net) == Done{payment(t, net, b)} : I.Parse(T.Payment)}

def token_success(raw, net, b, t, framed, size, decoded, wire):
  +p = payment(t, net, b)
  +canonical : {T.canonical(raw, p) == True{} : Bool} =
    (%Equal.sym(I.Octets, raw, T.raw(p), wire) : {T.canonical(_, p) == True{} : Bool}; Token.canonical_transfer(p))
  %Equal.sym(I.Parse(I.Octets), I.body(raw), Done{b}, framed) :
    {Result.bind(&2, &2, String, I.Octets, T.Payment, _, x => T.body(~T.admit, raw, net, x)) == Done{p} : I.Parse(T.Payment)}
  %Equal.sym(Bool, supported(b), True{}, size) :
    {Result.bind(&2, &2, String, Unit, T.Payment, I.check(_, "Invalid ERC-20 payload length"), u => T.fields_at(~T.admit, raw, net, b, cut(b))) == Done{p} : I.Parse(T.Payment)}
  %Equal.sym(I.Parse(I.Transfer), I.decode(T.prefix(b, cut(b)), net), Done{t}, decoded) :
    {Result.bind(&2, &2, String, I.Transfer, T.Payment, _, x => T.admit(raw, payment(x, net, b))) == Done{p} : I.Parse(T.Payment)}
  %Equal.sym(Bool, T.canonical(raw, p), True{}, canonical) :
    {Result.bind(&2, &2, String, Unit, T.Payment, I.check(_, "Expected canonical ERC-20 transfer with zero native value"), u => Done{p}) == Done{p} : I.Parse(T.Payment)}
  {==}

law separate_domains:
  for +a: I.Network
  for +b: I.Network
  {String.eq(I.scope(a), T.scope(b)) == False{} : Bool}

def separate_domains(a, b):
  match a b:
    case I.Ethereum{} I.Ethereum{}:
      {==}
    case I.Ethereum{} I.Sepolia{}:
      {==}
    case I.Ethereum{} I.HyperEVM{}:
      {==}
    case I.Ethereum{} I.HyperEVMMainnet{}:
      {==}
    case I.Sepolia{} I.Ethereum{}:
      {==}
    case I.Sepolia{} I.Sepolia{}:
      {==}
    case I.Sepolia{} I.HyperEVM{}:
      {==}
    case I.Sepolia{} I.HyperEVMMainnet{}:
      {==}
    case I.HyperEVM{} I.Ethereum{}:
      {==}
    case I.HyperEVM{} I.Sepolia{}:
      {==}
    case I.HyperEVM{} I.HyperEVM{}:
      {==}
    case I.HyperEVM{} I.HyperEVMMainnet{}:
      {==}
    case I.HyperEVMMainnet{} I.Ethereum{}:
      {==}
    case I.HyperEVMMainnet{} I.Sepolia{}:
      {==}
    case I.HyperEVMMainnet{} I.HyperEVM{}:
      {==}
    case I.HyperEVMMainnet{} I.HyperEVMMainnet{}:
      {==}
