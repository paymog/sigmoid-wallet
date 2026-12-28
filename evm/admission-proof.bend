import Base
import ./parse-proof.bend as P
import ../address-proof.bend as AP
import ./intent.bend as I
import ./policy.bend as S
import ./token.bend as T
import ./grant.bend as G
import ./grant-proof.bend as Grant
import ./signing-proof.bend as Sign
import ./address.bend as Address
import ./deposit.bend as Deposit
import ./review.bend as Review
import ../decoding.bend as D
import ../wallet/evm-auth-proof.bend as Auth

def success(-A: Data, result: I.Parse(A)) -> Bool:
  match result:
    case Done{_}: True{}
    case Fail{_}: False{}

def remaining(+f: I.Field) -> I.Parse(I.Transfer):
  Result.bind(&2, &2, String, I.Field, I.Transfer, I.integer(I.rest(f), 8n), n => I.after_nonce(I.bytes(f), n))

def valid(net: I.Network, bytes: I.Octets, +f: I.Field, t: I.Transfer) -> Type:
  {I.integer(bytes, 32n) == Done{f} : I.Parse(I.Field)} & {I.bytes(f) == I.chain(net) : I.Octets} &
  {remaining(f) == Done{t} : I.Parse(I.Transfer)}

def decode(+net: I.Network, +bytes: I.Octets, +f: I.Field, +t: I.Transfer, h: valid(net, bytes, f, t)) ->
    {I.decode(bytes, net) == Done{t} : I.Parse(I.Transfer)}:
  (first, id, rest) = h
  +ok : {I.equal_bytes(I.bytes(f), I.chain(net)) == True{} : Bool} =
    (%id : {I.equal_bytes(I.bytes(f), _) == True{} : Bool}; Auth.refl(I.bytes(f)))
  %Equal.sym(I.Parse(I.Field), I.integer(bytes, 32n), Done{f}, first) :
    {Result.bind(&2, &2, String, I.Field, I.Transfer, _, x => I.after_chain(net, x)) == Done{t} : I.Parse(I.Transfer)}
  %Equal.sym(Bool, I.equal_bytes(I.bytes(f), I.chain(net)), True{}, ok) :
    {Result.bind(&2, &2, String, Unit, I.Transfer, I.check(_, "Transaction chain ID does not match the network"), _ => remaining(f)) == Done{t} : I.Parse(I.Transfer)}
  rest

def pass(-A: Data, +r: I.Parse(A), +p: A, -next: A -> I.Parse(S.Accepted<A>),
    ok: {r == Done{p} : I.Parse(A)}, h: {success(S.Accepted<A>, next(p)) == True{} : Bool}) ->
    {success(S.Accepted<A>, Result.bind(&2, &2, String, A, S.Accepted<A>, r, next)) == True{} : Bool}:
  %Equal.sym(I.Parse(A), r, Done{p}, ok) : {success(S.Accepted<A>, Result.bind(&2, &2, String, A, S.Accepted<A>, _, next)) == True{} : Bool}
  h

def fits(cost: Maybe<&2, Word(256n)>) -> Bool:
  Maybe.is_some(&2, Word(256n), cost)

def native_checks(+plan: I.Plan, scale: Nat) -> Type:
  I.Plan{_, _, _, I.Transfer{_, _, _, cap, gas, _, value}} = plan
  {fits(S.cost(gas, cap)) == True{} : Bool} &
  {Maybe.is_some(&2, List<&2, String>, Address.review(D.hex_encode, plan)) == True{} : Bool} &
  {Bool.not(S.deposit(plan)) || Deposit.valid(value, scale) == True{} : Bool}

def finish(-A: Data, +cost: Maybe<&2, Word(256n)>, +review: Maybe<&2, List<&2, String>>, +allowed: Bool,
    +p: A, +scope: String, +raw: I.Octets, +signer: String, +net: I.Network, +asset: String, +to: I.Octets, +value: I.Octets,
    h: {fits(cost) == True{} : Bool}, shown: {Maybe.is_some(&2, List<&2, String>, review) == True{} : Bool}, ok: {allowed == True{} : Bool}) ->
    {success(S.Accepted<A>, S.finish(A, cost, review, p, scope, raw, signer, net, asset, to, value, allowed)) == True{} : Bool}:
  match cost review allowed:
    case None{} _ _: h
    case Some{_} None{} _: shown
    case Some{_} Some{_} False{}: ok
    case Some{_} Some{_} True{}: {==}

def native(+p: I.Plan, +signer: String, +scale: Nat, h: native_checks(p, scale)) ->
    {success(S.Accepted<I.Plan>, S.native(signer, p, scale)) == True{} : Bool}:
  I.Plan{_, _, net, I.Transfer{_, _, _, cap, gas, to, +value}} = p
  (fee, shown, ok) = h
  finish(I.Plan, S.cost(gas, cap), Address.review(D.hex_encode, p), Bool.not(S.deposit(p)) || Deposit.valid(value, scale),
    p, Review.scope(p), I.preimage(p), signer, net, ":native", to, value, fee, shown, ok)

def affordable(p: T.Payment) -> Bool:
  T.Payment{_, _, _, cap, gas, _, _, _} = p
  fits(S.cost(gas, cap))

def token(+p: T.Payment, +signer: String, fee: {affordable(p) == True{} : Bool}) ->
    {success(S.Accepted<T.Payment>, S.token(signer, p)) == True{} : Bool}:
  T.Payment{+net, _, _, cap, gas, contract, to, value} = p
  finish(T.Payment, S.cost(gas, cap), Some{T.lines(~D.hex_encode, p)}, True{}, p, T.scope(net), T.raw(p), signer, net,
    ":erc20:" ++ D.hex_encode(contract), to, value, fee, {==}, {==})

def grant(+p: T.Payment, +signer: String, +cost: Maybe<&2, Word(256n)>, h: {fits(cost) == True{} : Bool}) ->
    {success(S.Accepted<T.Payment>, G.finish(cost, signer, p)) == True{} : Bool}:
  T.Payment{_, _, _, _, _, _, _, _} = p
  match cost:
    case None{}: h
    case Some{_}: {==}

def grant_ok(+p: T.Payment, +signer: String, fee: {affordable(p) == True{} : Bool}) ->
    {success(S.Accepted<T.Payment>, G.review(signer, p)) == True{} : Bool}:
  T.Payment{_, _, _, cap, gas, _, _, _} = p
  grant(p, signer, S.cost(gas, cap), fee)

def unpack(+r: I.Parse(T.Payment), +p: T.Payment, h: {Grant.parsed(r) == Some{p} : Maybe<&2, T.Payment>}) ->
    {r == Done{p} : I.Parse(T.Payment)}:
  match r:
    case Fail{e}:
      AP.impossible({Fail{e} == Done{p} : I.Parse(T.Payment)}, Equal.cong(Maybe<&2, T.Payment>, Bool, m => Maybe.is_some(&2, T.Payment, m), None{}, Some{p}, h))
    case Done{q}:
      Equal.cong(Maybe<&2, T.Payment>, I.Parse(T.Payment), m => Done{Maybe.default(&2, T.Payment, m, p)}, Some{q}, Some{p}, h)

def approval(+raw: I.Octets, +net: I.Network, +body: I.Octets, +t: I.Transfer, +p: T.Payment,
    frame: {I.body(raw) == Done{body} : I.Parse(I.Octets)}, size: {Sign.supported(body) == True{} : Bool},
    decode: {I.decode(T.prefix(body, Sign.cut(body)), net) == Done{t} : I.Parse(I.Transfer)},
    valid: {Grant.permitted(raw, Grant.arguments(t, net, body)) == Some{p} : Maybe<&2, T.Payment>}) ->
    {G.prepare(raw, net) == Done{p} : I.Parse(T.Payment)}:
  exact = Pair.fst({Grant.parsed(G.prepare(raw, net)) == Grant.spec(raw, net, I.body(raw)) : Maybe<&2, T.Payment>},
    P.OnDone(T.Payment, G.prepare(raw, net), q => {raw == G.raw(q) : I.Octets} & {Grant.parsed(T.prepare(raw, net)) == None{} : Maybe<&2, T.Payment>}), Grant.exact_admission(raw, net))
  unpack(G.prepare(raw, net), p, Equal.trans(Maybe<&2, T.Payment>, Grant.parsed(G.prepare(raw, net)), Grant.spec(raw, net, I.body(raw)), Some{p}, exact,
    (%Equal.sym(I.Parse(I.Octets), I.body(raw), Done{body}, frame) : {Grant.spec(raw, net, _) == Some{p} : Maybe<&2, T.Payment>}
     %Equal.sym(Bool, Sign.supported(body), True{}, size) : {Grant.candidate(raw, net, body, _) == Some{p} : Maybe<&2, T.Payment>}
     %Equal.sym(I.Parse(I.Transfer), I.decode(T.prefix(body, Sign.cut(body)), net), Done{t}, decode) : {Grant.expected(raw, net, body, _) == Some{p} : Maybe<&2, T.Payment>}
     valid)))

# Chain equality alone misses fee overflow, zero spenders and unlimited approvals.
law accepts_valid:
  for +net: I.Network
  for +raw: I.Octets
  for +signer: String
  for +scale: Nat
  for +body: I.Octets
  for +f: I.Field
  for +t: I.Transfer
  for +frame: {I.body(raw) == Done{body} : I.Parse(I.Octets)}
  (valid(net, body, f, t) -> native_checks(I.Plan{raw, body, net, t}, scale) ->
    {success(S.Accepted<I.Plan>, S.decide(raw, net, signer, scale)) == True{} : Bool}) &
  (valid(net, T.prefix(body, Sign.cut(body)), f, t) -> @+size:{Sign.supported(body) == True{} : Bool} ->
    @+fee:{affordable(Sign.payment(t, net, body)) == True{} : Bool} ->
    (({raw == T.raw(Sign.payment(t, net, body)) : I.Octets} -> {success(S.Accepted<T.Payment>, S.decide_token(raw, net, signer)) == True{} : Bool}) &
     ({Grant.permitted(raw, Grant.arguments(t, net, body)) == Some{Sign.payment(t, net, body)} : Maybe<&2, T.Payment>} ->
      {success(S.Accepted<T.Payment>, G.decide(raw, net, signer)) == True{} : Bool})))

def accepts_valid(net, raw, signer, scale, body, f, t, frame):
  +plan : I.Plan = I.Plan{raw, body, net, t}
  +p = Sign.payment(t, net, body)
  (h => checks => pass(I.Plan, I.prepare(raw, net), plan, q => S.native(signer, q, scale),
    Sign.native_success(raw, net, body, t, frame, decode(net, body, f, t, h)), native(plan, signer, scale, checks)),
   h => +size => +fee =>
    (+fields = decode(net, T.prefix(body, Sign.cut(body)), f, t, h);
     (wire => pass(T.Payment, T.prepare(raw, net), p, q => S.token(signer, q), Sign.token_success(raw, net, body, t, frame, size, fields, wire), token(p, signer, fee)),
      ok => pass(T.Payment, G.prepare(raw, net), p, q => G.review(signer, q), approval(raw, net, body, t, p, frame, size, fields, ok), grant_ok(p, signer, fee)))))
