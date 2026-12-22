import Base
import ./intent.bend as I
import ./deposit.bend as Deposit
import ./token.bend as T
import ./policy.bend as S
import ./address.bend as Address
import ./review.bend as Review
import ./parse-proof.bend as P
import ./signing-proof.bend as Sign
import ./fee-proof.bend as Fee
import ./LAWS.bend as L
import ../amount.bend as Amount
import ../decoding.bend as D
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-lemmas@0.1.5.1/lemmas.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N

def product(gas: I.Octets, cap: I.Octets) -> Nat:
  Nat.mul(Word.to_nat(256n, S.units(gas)), Word.to_nat(256n, S.units(cap)))

def fields(signer: String, chain: I.Octets, asset: String, to: I.Octets, value: I.Octets, gas: I.Octets, cap: I.Octets, +facts: F.Facts) -> Type:
  F.Facts{_, _, _, _, _, +fee} = facts
  +net = "evm:" ++ Amount.decimal(chain)
  {facts == F.Facts{net, signer, R.Transfer{}, net ++ asset, [F.Payment{"0x" ++ D.hex_encode(to), S.units(value)}], fee} : F.Facts} &
  {Word.to_nat(256n, fee) == product(gas, cap) : Nat}

def native(+d: Nat, +raw: I.Octets, +net: I.Network, signer: String, sig: I.Octets, a: S.Accepted<I.Plan>) -> Type:
  S.Accepted{+p, scope, lines, preimage, facts} = a
  I.Plan{_, _, _, I.Transfer{id, _, _, cap, gas, to, +value}} = p
  {I.prepare(raw, net) == Done{p} : I.Parse(I.Plan)} & L.agreement(raw, net, sig, D.hex_encode, p) &
  {preimage == I.preimage(p) : I.Octets} & {scope == Review.scope(p) : String} &
  {Address.review(D.hex_encode, p) == Some{lines} : Maybe<&2, List<&2, String>>} &
  {Bool.not(S.deposit(p)) || Deposit.valid(value, d) == True{} : Bool} &
  fields(signer, id, ":native", to, value, gas, cap, facts)

def token(+raw: I.Octets, net: I.Network, signer: String, sig: I.Octets, a: S.Accepted<T.Payment>) -> Type:
  S.Accepted{+p, scope, lines, preimage, facts} = a
  T.Payment{+network, _, _, cap, gas, contract, to, value} = p
  {T.prepare(raw, net) == Done{p} : I.Parse(T.Payment)} & Sign.agreed(~D.hex_encode, raw, sig, p) &
  {preimage == T.raw(p) : I.Octets} & {scope == T.scope(network) : String} &
  {Some{T.lines(~D.hex_encode, p)} == Some{lines} : Maybe<&2, List<&2, String>>} &
  fields(signer, I.chain(network), ":erc20:" ++ D.hex_encode(contract), to, value, gas, cap, facts)

def prepared(-A: Data, +r: I.Parse(A), -post: A -> Type, h: P.OnDone(A, r, post)) ->
  P.OnDone(A, r, p => {r == Done{p} : I.Parse(A)} & post(p)):
  match r:
    case Fail{_}: Unit{}
    case Done{_}: ({==}, h)

def finish(-A: Data, -post: S.Accepted<A> -> Type, +p: A, +scope: String, +preimage: I.Octets, +signer: String,
  +id: I.Octets, +asset: String, +to: I.Octets, +value: I.Octets, +gas: I.Octets, +cap: I.Octets,
  +cost: Maybe<&2, Word(256n)>, +review: Maybe<&2, List<&2, String>>, +allowed: Bool, exact: Fee.exact(256n, product(gas, cap), cost),
  give: @+lines:List<&2, String> -> @+facts:F.Facts -> {review == Some{lines} : Maybe<&2, List<&2, String>>} ->
    {allowed == True{} : Bool} -> fields(signer, id, asset, to, value, gas, cap, facts) -> post(S.Accepted{p, scope, lines, preimage, facts})) ->
  P.OnDone(S.Accepted<A>, S.finish(A, cost, review, p, scope, preimage, signer, id, asset, to, value, allowed), post):
  match cost review allowed:
    case None{} _ _: Unit{}
    case Some{_} None{} _: Unit{}
    case Some{_} Some{_} False{}: Unit{}
    case Some{amount} Some{lines} True{}:
      +network = "evm:" ++ Amount.decimal(id)
      give(lines, F.Facts{network, signer, R.Transfer{}, network ++ asset, [F.Payment{"0x" ++ D.hex_encode(to), S.units(value)}], amount}, {==}, {==}, ({==}, exact))

def native_step(+d: Nat, +raw: I.Octets, +net: I.Network, +signer: String, +sig: I.Octets, +p: I.Plan,
  h: {I.prepare(raw, net) == Done{p} : I.Parse(I.Plan)} & L.agreement(raw, net, sig, D.hex_encode, p)) ->
  P.OnDone(S.Accepted<I.Plan>, S.native(signer, p, d), a => native(d, raw, net, signer, sig, a)):
  I.Plan{_, _, _, I.Transfer{id, _, _, +cap, +gas, to, +value}} = p
  (ok, agreement) = h
  finish(I.Plan, a => native(d, raw, net, signer, sig, a), p, Review.scope(p), I.preimage(p), signer,
    id, ":native", to, value, gas, cap, S.cost(gas, cap), Address.review(D.hex_encode, p), Bool.not(S.deposit(p)) || Deposit.valid(value, d),
    Fee.product(256n, S.units(gas), S.units(cap)), +lines => +facts => shown => allowed => matches =>
      (ok, (agreement, ({==}, ({==}, (shown, (allowed, matches)))))))

law decided_native:
  for +d: Nat
  for +raw: I.Octets
  for +net: I.Network
  for +signer: String
  for +sig: I.Octets
  for +a: S.Accepted<I.Plan>
  for success: {S.decide(raw, net, signer, d) == Done{a} : I.Parse(S.Accepted<I.Plan>)}
  native(d, raw, net, signer, sig, a)

def decided_native(d, raw, net, signer, sig, a, success):
  %success : P.OnDone(S.Accepted<I.Plan>, _, x => native(d, raw, net, signer, sig, x))
  P.bind(I.Plan, S.Accepted<I.Plan>, p => {I.prepare(raw, net) == Done{p} : I.Parse(I.Plan)} & L.agreement(raw, net, sig, D.hex_encode, p),
    x => native(d, raw, net, signer, sig, x), I.prepare(raw, net), p => S.native(signer, p, d),
    prepared(I.Plan, I.prepare(raw, net), p => L.agreement(raw, net, sig, D.hex_encode, p), L.review_matches_preimage(raw, net, sig, D.hex_encode)),
    native_step(d, raw, net, signer, sig))

def token_step(+raw: I.Octets, +net: I.Network, +signer: String, +sig: I.Octets, +p: T.Payment,
  h: {T.prepare(raw, net) == Done{p} : I.Parse(T.Payment)} & Sign.agreed(~D.hex_encode, raw, sig, p)) ->
  P.OnDone(S.Accepted<T.Payment>, S.token(signer, p), a => token(raw, net, signer, sig, a)):
  T.Payment{+network, _, _, +cap, +gas, contract, to, value} = p
  (ok, agreement) = h
  finish(T.Payment, a => token(raw, net, signer, sig, a), p, T.scope(network), T.raw(p), signer,
    I.chain(network), ":erc20:" ++ D.hex_encode(contract), to, value, gas, cap, S.cost(gas, cap), Some{T.lines(~D.hex_encode, p)}, True{},
    Fee.product(256n, S.units(gas), S.units(cap)), +lines => +facts => shown => _ => matches =>
      (ok, (agreement, ({==}, ({==}, (shown, matches))))))

law decided_token:
  for +raw: I.Octets
  for +net: I.Network
  for +signer: String
  for +sig: I.Octets
  for +a: S.Accepted<T.Payment>
  for success: {S.decide_token(raw, net, signer) == Done{a} : I.Parse(S.Accepted<T.Payment>)}
  token(raw, net, signer, sig, a)

def decided_token(raw, net, signer, sig, a, success):
  agreed = Pair.snd(L.accepted(raw, net, sig, D.hex_encode, I.prepare(raw, net)),
    P.OnDone(T.Payment, T.prepare(raw, net), p => Sign.agreed(~D.hex_encode, raw, sig, p)),
    Sign.signing_payloads(~D.hex_encode, raw, net, sig))
  %success : P.OnDone(S.Accepted<T.Payment>, _, x => token(raw, net, signer, sig, x))
  P.bind(T.Payment, S.Accepted<T.Payment>, p => {T.prepare(raw, net) == Done{p} : I.Parse(T.Payment)} & Sign.agreed(~D.hex_encode, raw, sig, p),
    x => token(raw, net, signer, sig, x), T.prepare(raw, net), p => S.token(signer, p),
    prepared(T.Payment, T.prepare(raw, net), p => Sign.agreed(~D.hex_encode, raw, sig, p), agreed),
    token_step(raw, net, signer, sig))

def too_large(+gas: I.Octets, +cap: I.Octets, high: N.le(W.pow2(256n), product(gas, cap))) ->
  {S.cost(gas, cap) == None{} : Maybe<&2, Word(256n)>}:
  Fee.overflow(256n, product(gas, cap), S.cost(gas, cap), Fee.product(256n, S.units(gas), S.units(cap)), high)

def reject(-A: Data, +result: I.Parse(A), +p: A, -next: A -> I.Parse(S.Accepted<A>),
  ok: {result == Done{p} : I.Parse(A)}, failed: {next(p) == Fail{"EVM maximum fee exceeds 256 bits"} : I.Parse(S.Accepted<A>)}) ->
  {Result.bind(&2, &2, String, A, S.Accepted<A>, result, next) == Fail{"EVM maximum fee exceeds 256 bits"} : I.Parse(S.Accepted<A>)}:
  %Equal.sym(I.Parse(A), result, Done{p}, ok) :
    {Result.bind(&2, &2, String, A, S.Accepted<A>, _, next) == Fail{"EVM maximum fee exceeds 256 bits"} : I.Parse(S.Accepted<A>)}
  failed

def failed(-A: Data, +cost: Maybe<&2, Word(256n)>, +review: Maybe<&2, List<&2, String>>, +plan: A, +scope: String, +preimage: I.Octets,
  +signer: String, +id: I.Octets, +asset: String, +to: I.Octets, +value: I.Octets, +allowed: Bool, h: {cost == None{} : Maybe<&2, Word(256n)>}) ->
  {S.finish(A, cost, review, plan, scope, preimage, signer, id, asset, to, value, allowed) == Fail{"EVM maximum fee exceeds 256 bits"} : I.Parse(S.Accepted<A>)}:
  %Equal.sym(Maybe<&2, Word(256n)>, cost, None{}, h) :
    {S.finish(A, _, review, plan, scope, preimage, signer, id, asset, to, value, allowed) == Fail{"EVM maximum fee exceeds 256 bits"} : I.Parse(S.Accepted<A>)}
  {==}

law native_overflow:
  for +d: Nat
  for +raw: I.Octets
  for +net: I.Network
  for +signer: String
  for +bytes: I.Octets
  for +payload: I.Octets
  for +network: I.Network
  for +id: I.Octets
  for +nonce: I.Octets
  for +tip: I.Octets
  for +cap: I.Octets
  for +gas: I.Octets
  for +to: I.Octets
  for +value: I.Octets
  for ok: {I.prepare(raw, net) == Done{I.Plan{bytes, payload, network, I.Transfer{id, nonce, tip, cap, gas, to, value}}} : I.Parse(I.Plan)}
  for high: N.le(W.pow2(256n), product(gas, cap))
  {S.decide(raw, net, signer, d) == Fail{"EVM maximum fee exceeds 256 bits"} : I.Parse(S.Accepted<I.Plan>)}

def native_overflow(d, raw, net, signer, bytes, payload, network, id, nonce, tip, cap, gas, to, value, ok, high):
  +p : I.Plan = I.Plan{bytes, payload, network, I.Transfer{id, nonce, tip, cap, gas, to, value}}
  reject(I.Plan, I.prepare(raw, net), p, x => S.native(signer, x, d), ok,
    failed(I.Plan, S.cost(gas, cap), Address.review(D.hex_encode, p), p, Review.scope(p), I.preimage(p),
      signer, id, ":native", to, value, Bool.not(S.deposit(p)) || Deposit.valid(value, d), too_large(gas, cap, high)))

law token_overflow:
  for +raw: I.Octets
  for +net: I.Network
  for +signer: String
  for +network: I.Network
  for +nonce: I.Octets
  for +tip: I.Octets
  for +cap: I.Octets
  for +gas: I.Octets
  for +contract: I.Octets
  for +to: I.Octets
  for +value: I.Octets
  for ok: {T.prepare(raw, net) == Done{T.Payment{network, nonce, tip, cap, gas, contract, to, value}} : I.Parse(T.Payment)}
  for high: N.le(W.pow2(256n), product(gas, cap))
  {S.decide_token(raw, net, signer) == Fail{"EVM maximum fee exceeds 256 bits"} : I.Parse(S.Accepted<T.Payment>)}

def token_overflow(raw, net, signer, network, nonce, tip, cap, gas, contract, to, value, ok, high):
  +p : T.Payment = T.Payment{network, nonce, tip, cap, gas, contract, to, value}
  reject(T.Payment, T.prepare(raw, net), p, x => S.token(signer, x), ok,
    failed(T.Payment, S.cost(gas, cap), Some{T.lines(~D.hex_encode, p)}, p, T.scope(network), T.raw(p),
      signer, I.chain(network), ":erc20:" ++ D.hex_encode(contract), to, value, True{}, too_large(gas, cap, high)))
