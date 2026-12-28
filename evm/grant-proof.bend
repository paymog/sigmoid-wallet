import Base
import ../spend/decision.bend as Gate
import ../spend/decision-proof.bend as Decision
import ../spend/allow.bend as Allow
import ../spend/second.bend as Second
import bend-mathlib@0.8.0.0/bool.bend as B
import ../spend/ceiling.bend as C
import ../spend/ceiling-proof.bend as CP
import ../spend/sum-proof.bend as Sum
import ../spend/decimal-proof.bend as Decimal
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import ./policy.bend as S
import ./policy-proof.bend as Policy
import ./fee-proof.bend as Fee
import ./LAWS.bend as L
import ../amount.bend as Amount
import ../decoding.bend as D
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ./grant.bend as G
import ./intent.bend as I
import ./token.bend as T
import ./wire.bend as W
import ./signing-proof.bend as Sign
import ./parse-proof.bend as P
import ../wallet/evm-auth-proof.bend as Auth

def no(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def different(+a: I.Octets, +b: I.Octets) -> Type:
  {List.length(&2, Nat, a) == List.length(&2, Nat, b) : Nat} & {I.equal_bytes(a, b) == False{} : Bool}

def cons(+x: Nat, +a: I.Octets, +b: I.Octets, h: different(a, b)) -> different(x <> a, x <> b):
  (len, neq) = h
  (Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nat, a), List.length(&2, Nat, b), len),
   (%Equal.sym(Bool, I.equal_bytes(a, b), False{}, neq) : {Bool.and(Nat.is_eq(x, x), _) == False{} : Bool}; no(Nat.is_eq(x, x))))

def prefix(+xs: I.Octets, +a: I.Octets, +b: I.Octets, h: different(a, b)) ->
  different(List.append(&2, Nat, xs, a), List.append(&2, Nat, xs, b)):
  match xs:
    case Nil{}: h
    case x <> rest:
      cons(x, List.append(&2, Nat, rest, a), List.append(&2, Nat, rest, b), prefix(rest, a, b, h))

def packet(short: Bool, +n: Nat, +a: I.Octets, +b: I.Octets, h: {I.equal_bytes(a, b) == False{} : Bool}) ->
  {I.equal_bytes(W.list_packet(short, n, a), W.list_packet(short, n, b)) == False{} : Bool}:
  match short:
    case True{}:
      +m = Nat.add(192n, n)
      %Equal.sym(Bool, I.equal_bytes(a, b), False{}, h) : {Bool.and(Nat.is_eq(m, m), _) == False{} : Bool}
      no(Nat.is_eq(m, m))
    case False{}:
      %Equal.sym(Bool, I.equal_bytes(a, b), False{}, h) : {Bool.and(Nat.is_eq(n, n), _) == False{} : Bool}
      no(Nat.is_eq(n, n))

def wrap(+a: I.Octets, +b: I.Octets, h: different(a, b)) -> {I.equal_bytes(W.packet(a), W.packet(b)) == False{} : Bool}:
  (len, neq) = h
  +n = List.length(&2, Nat, a)
  %len : {I.equal_bytes(W.packet(a), W.list_packet(Nat.is_lt(_, 56n), _, b)) == False{} : Bool}
  packet(Nat.is_lt(n, 56n), n, a, b, neq)

def distinct(+p: T.Payment) -> {T.canonical(G.raw(p), p) == False{} : Bool}:
  T.Payment{net, nonce, tip, cap, gas, contract, who, value} = p
  +a : I.Octets = 128n <> 184n <> 68n <> List.append(&2, Nat, G.calldata(who, value), [192n])
  +b : I.Octets = 128n <> 184n <> 68n <> List.append(&2, Nat, T.calldata(who, value), [192n])
  +x : I.Octets = 148n <> contract
  +y = W.scalar(gas)
  +z = W.scalar(cap)
  +u = W.scalar(tip)
  +v = W.scalar(nonce)
  +w = W.scalar(I.chain(net))
  h0 = prefix(x, a, b, ({==}, {==}))
  +a0 = List.append(&2, Nat, x, a)
  +b0 = List.append(&2, Nat, x, b)
  h1 = prefix(y, a0, b0, h0)
  +a1 = List.append(&2, Nat, y, a0)
  +b1 = List.append(&2, Nat, y, b0)
  h2 = prefix(z, a1, b1, h1)
  +a2 = List.append(&2, Nat, z, a1)
  +b2 = List.append(&2, Nat, z, b1)
  h3 = prefix(u, a2, b2, h2)
  +a3 = List.append(&2, Nat, u, a2)
  +b3 = List.append(&2, Nat, u, b2)
  h4 = prefix(v, a3, b3, h3)
  +a4 = List.append(&2, Nat, v, a3)
  +b4 = List.append(&2, Nat, v, b3)
  h5 = prefix(w, a4, b4, h4)
  wrap(T.encode(~G.calldata, p), T.fields(p), h5)

def parsed(result: I.Parse(T.Payment)) -> Maybe<&2, T.Payment>:
  match result:
    case Fail{_}: None{}
    case Done{p}: Some{p}

def outcome(+input: I.Octets, +grant: I.Parse(T.Payment), transfer: I.Parse(T.Payment), expected: Maybe<&2, T.Payment>) -> Type:
  {parsed(grant) == expected : Maybe<&2, T.Payment>} &
  P.OnDone(T.Payment, grant, p => {input == G.raw(p) : I.Octets} & {parsed(transfer) == None{} : Maybe<&2, T.Payment>})

def allowed(+p: T.Payment, canonical: Bool, zero: Bool, unlimited: Bool) -> Maybe<&2, T.Payment>:
  Bool.pick(Maybe<&2, T.Payment>, canonical && Bool.not(zero) && Bool.not(unlimited), Some{p}, None{})

def checks(+input: I.Octets, +p: T.Payment, +canonical: Bool, +zero: Bool, +unlimited: Bool, +ok: {I.equal_bytes(input, G.raw(p)) == canonical : Bool}) ->
  outcome(input, Result.bind(&2, &2, String, Unit, T.Payment, I.check(canonical, "Expected canonical ERC-20 approval with zero native value"), _ =>
    Result.bind(&2, &2, String, Unit, T.Payment, I.check(Bool.not(zero), "Zero spender"), _ =>
      Result.bind(&2, &2, String, Unit, T.Payment, I.check(Bool.not(unlimited), "Unlimited approval"), _ => Done{p}))),
    T.admit(input, p), allowed(p, canonical, zero, unlimited)):
  match canonical zero unlimited:
    case False{} _ _: ({==}, Unit{})
    case True{} True{} _: ({==}, Unit{})
    case True{} False{} True{}: ({==}, Unit{})
    case True{} False{} False{}:
      +eq = Auth.exact(input, G.raw(p), ok)
      ({==}, (eq, (%Equal.sym(I.Octets, input, G.raw(p), eq) : {parsed(T.admit(_, p)) == None{} : Maybe<&2, T.Payment>}
        %Equal.sym(Bool, T.canonical(G.raw(p), p), False{}, distinct(p)) :
          {parsed(Result.bind(&2, &2, String, Unit, T.Payment, I.check(_, "Expected canonical ERC-20 transfer with zero native value"), _ => Done{p})) == None{} : Maybe<&2, T.Payment>}
        {==})))

def payload(+p: T.Payment) -> I.Octets:
  T.Payment{net, nonce, tip, cap, gas, contract, spender, units} = p
  args = List.append(&2, Nat, spender, units)
  call : I.Octets = 9n <> 94n <> 167n <> 179n <> List.append(&2, Nat, List.replicate(Nat, 12n, 0n), args)
  suffix : I.Octets = 148n <> List.append(&2, Nat, contract, 128n <> 184n <> 68n <> List.append(&2, Nat, call, [192n]))
  List.append(&2, Nat, W.scalar(I.chain(net)), List.append(&2, Nat, W.scalar(nonce), List.append(&2, Nat, W.scalar(tip), List.append(&2, Nat, W.scalar(cap), List.append(&2, Nat, W.scalar(gas), suffix)))))

def permitted(input: I.Octets, +p: T.Payment) -> Maybe<&2, T.Payment>:
  T.Payment{_, _, _, _, _, _, spender, units} = p
  allowed(p, I.equal_bytes(input, W.packet(payload(p))), I.equal_bytes(spender, List.replicate(Nat, 20n, 0n)), I.equal_bytes(units, List.replicate(Nat, 32n, 255n)))

def valid(+input: I.Octets, +p: T.Payment) -> outcome(input, G.admit(input, p), T.admit(input, p), permitted(input, p)):
  T.Payment{_, _, _, _, _, _, spender, units} = p
  checks(input, p, I.equal_bytes(input, G.raw(p)), I.equal_bytes(spender, List.replicate(Nat, 20n, 0n)), I.equal_bytes(units, List.replicate(Nat, 32n, 255n)), {==})

def arguments(t: I.Transfer, net: I.Network, +b: I.Octets) -> T.Payment:
  I.Transfer{_, nonce, tip, cap, gas, contract, _} = t
  +suffix = List.drop(&2, Nat, b, Sign.cut(b))
  T.Payment{net, nonce, tip, cap, gas, contract, List.take(&2, Nat, List.drop(&2, Nat, suffix, 18n), 20n), List.take(&2, Nat, List.drop(&2, Nat, suffix, 38n), 32n)}

def expected(input: I.Octets, net: I.Network, b: I.Octets, decoded: I.Parse(I.Transfer)) -> Maybe<&2, T.Payment>:
  match decoded:
    case Fail{_}: None{}
    case Done{t}:
      permitted(input, arguments(t, net, b))

def decoded(+input: I.Octets, +net: I.Network, +b: I.Octets, +r: I.Parse(I.Transfer)) ->
  outcome(input, Result.bind(&2, &2, String, I.Transfer, T.Payment, r, t => G.admit(input, Sign.payment(t, net, b))),
    Result.bind(&2, &2, String, I.Transfer, T.Payment, r, t => T.admit(input, Sign.payment(t, net, b))), expected(input, net, b, r)):
  match r:
    case Fail{_}: ({==}, Unit{})
    case Done{I.Transfer{id, nonce, tip, cap, gas, contract, value}}:
      valid(input, Sign.payment(I.Transfer{id, nonce, tip, cap, gas, contract, value}, net, b))

def candidate(+input: I.Octets, +net: I.Network, +b: I.Octets, size: Bool) -> Maybe<&2, T.Payment>:
  match size:
    case False{}: None{}
    case True{}: expected(input, net, b, I.decode(T.prefix(b, Sign.cut(b)), net))

def sized(+input: I.Octets, +net: I.Network, +b: I.Octets, +size: Bool) ->
  outcome(input, Result.bind(&2, &2, String, Unit, T.Payment, I.check(size, "Invalid ERC-20 payload length"), _ => T.fields_at(~G.admit, input, net, b, Sign.cut(b))),
    Result.bind(&2, &2, String, Unit, T.Payment, I.check(size, "Invalid ERC-20 payload length"), _ => T.fields_at(~T.admit, input, net, b, Sign.cut(b))), candidate(input, net, b, size)):
  match size:
    case False{}: ({==}, Unit{})
    case True{}: decoded(input, net, b, I.decode(T.prefix(b, Sign.cut(b)), net))

def spec(input: I.Octets, net: I.Network, frame: I.Parse(I.Octets)) -> Maybe<&2, T.Payment>:
  match frame:
    case Fail{_}: None{}
    case Done{+b}: candidate(input, net, b, Sign.supported(b))

def framed(+input: I.Octets, +net: I.Network, +frame: I.Parse(I.Octets)) ->
  outcome(input, Result.bind(&2, &2, String, I.Octets, T.Payment, frame, b => T.body(~G.admit, input, net, b)),
    Result.bind(&2, &2, String, I.Octets, T.Payment, frame, b => T.body(~T.admit, input, net, b)), spec(input, net, frame)):
  match frame:
    case Fail{_}: ({==}, Unit{})
    case Done{b}: sized(input, net, b, Sign.supported(b))

# A 69th byte, dirty padding or nonzero value can leave both decoded arguments unchanged.
law exact_admission:
  for +input: I.Octets
  for +net: I.Network
  outcome(input, G.prepare(input, net), T.prepare(input, net), spec(input, net, I.body(input)))

def exact_admission(input, net):
  framed(input, net, I.body(input))

def rows(+p: T.Payment) -> List<&2, F.Payment>:
  T.Payment{_, _, _, _, _, _, spender, +units} = p
  Bool.pick(List<&2, F.Payment>, I.equal_bytes(units, List.replicate(Nat, 32n, 0n)), [], [F.Payment{"0x" ++ D.hex_encode(spender), S.units(units)}])

def shown(+input: I.Octets, signer: String, +sig: I.Octets, a: S.Accepted<T.Payment>) -> Type:
  S.Accepted{+p, scope, lines, +preimage, +facts} = a
  T.Payment{+net, nonce, tip, +cap, +gas, +contract, spender, +units} = p
  F.Facts{_, _, _, _, _, +fee} = facts
  +id = I.spending(net)
  +body = payload(p)
  {input == preimage : I.Octets} & {preimage == W.packet(body) : I.Octets} &
  {G.signed(p, sig) == W.signed_packet(body, sig) : I.Octets} &
  {scope == I.scope(net) ++ ":approve" : String} &
  {lines == [Bool.pick(String, I.equal_bytes(units, List.replicate(Nat, 32n, 0n)), "Revoke ERC-20 allowance", "Grant ERC-20 allowance"),
   "Network: " ++ L.expected_name(net) ++ " chain ID: " ++ Amount.decimal(L.expected_chain(net)),
   "ERC-20 contract: 0x" ++ D.hex_encode(contract), "Spender: 0x" ++ D.hex_encode(spender),
   "Base units: " ++ Amount.decimal(units), "Nonce: " ++ Amount.decimal(nonce),
   "Gas limit: " ++ Amount.decimal(gas), "Max priority fee: " ++ Amount.decimal(tip) ++ " wei/gas",
   "Max fee: " ++ Amount.decimal(cap) ++ " wei/gas", "Contract behavior is not verified."] : List<&2, String>} &
  {facts == F.Facts{id, signer, R.Transfer{}, id ++ ":erc20:" ++ D.hex_encode(contract), rows(p), fee} : F.Facts} &
  {Word.to_nat(256n, fee) == Policy.product(gas, cap) : Nat}

def product(p: T.Payment) -> Nat:
  T.Payment{_, _, _, cap, gas, _, _, _} = p
  Policy.product(gas, cap)

def finish(+input: I.Octets, +signer: String, +sig: I.Octets, +p: T.Payment, +cost: Maybe<&2, Word(256n)>,
    h: {input == G.raw(p) : I.Octets}, fee: Fee.exact(256n, product(p), cost)) ->
    P.OnDone(S.Accepted<T.Payment>, G.finish(cost, signer, p), a => shown(input, signer, sig, a)):
  match p cost:
    case _ None{}: Unit{}
    case T.Payment{I.Ethereum{}, _, _, _, _, _, _, _} Some{_}: (h, ({==}, ({==}, ({==}, ({==}, ({==}, fee))))))
    case T.Payment{I.Sepolia{}, _, _, _, _, _, _, _} Some{_}: (h, ({==}, ({==}, ({==}, ({==}, ({==}, fee))))))
    case T.Payment{I.HyperEVM{}, _, _, _, _, _, _, _} Some{_}: (h, ({==}, ({==}, ({==}, ({==}, ({==}, fee))))))
    case T.Payment{I.HyperEVMMainnet{}, _, _, _, _, _, _, _} Some{_}: (h, ({==}, ({==}, ({==}, ({==}, ({==}, fee))))))
    case T.Payment{I.BaseMainnet{}, _, _, _, _, _, _, _} Some{_}: (h, ({==}, ({==}, ({==}, ({==}, ({==}, fee))))))
    case T.Payment{I.BaseSepolia{}, _, _, _, _, _, _, _} Some{_}: (h, ({==}, ({==}, ({==}, ({==}, ({==}, fee))))))

def step(+input: I.Octets, +net: I.Network, +signer: String, +sig: I.Octets, +p: T.Payment,
    h: {input == G.raw(p) : I.Octets} & {parsed(T.prepare(input, net)) == None{} : Maybe<&2, T.Payment>}) ->
    P.OnDone(S.Accepted<T.Payment>, G.review(signer, p), a => shown(input, signer, sig, a)):
  T.Payment{_, _, _, cap, gas, _, _, _} = p
  (ok, _) = h
  finish(input, signer, sig, p, S.cost(gas, cap), ok, Fee.product(256n, S.units(gas), S.units(cap)))

# Replacing just the spender leaves the contract, nonce and fee unchanged.
law reviewed_approval:
  for +input: I.Octets
  for +net: I.Network
  for +signer: String
  for +sig: I.Octets
  for +a: S.Accepted<T.Payment>
  for ok: {G.decide(input, net, signer) == Done{a} : I.Parse(S.Accepted<T.Payment>)}
  shown(input, signer, sig, a)

def reviewed_approval(input, net, signer, sig, a, ok):
  witness = Pair.snd({parsed(G.prepare(input, net)) == spec(input, net, I.body(input)) : Maybe<&2, T.Payment>},
    P.OnDone(T.Payment, G.prepare(input, net), p => {input == G.raw(p) : I.Octets} & {parsed(T.prepare(input, net)) == None{} : Maybe<&2, T.Payment>}), exact_admission(input, net))
  %ok : P.OnDone(S.Accepted<T.Payment>, _, x => shown(input, signer, sig, x))
  P.bind(T.Payment, S.Accepted<T.Payment>, p => {input == G.raw(p) : I.Octets} & {parsed(T.prepare(input, net)) == None{} : Maybe<&2, T.Payment>},
    x => shown(input, signer, sig, x), G.prepare(input, net), p => G.review(signer, p), witness, step(input, net, signer, sig))

def passes(sum: Maybe<&2, Word(256n)>, cap: Word(256n)) -> Bool:
  match sum:
    case None{}: False{}
    case Some{w}: CP.empty(C.limit(Some{cap}, w, C.Payment{}, C.Above{C.Payment{}}, []))

def both(b: Bool) -> {Bool.and(b, True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def compare(+w: Word(256n), +cap: Word(256n)) ->
  {passes(Some{w}, cap) == Nat.is_le(Sum.value(w), Sum.value(cap)) : Bool}:
  %both(Nat.is_le(Sum.value(w), Sum.value(cap))) : {passes(Some{w}, cap) == _ : Bool}
  CP.limit(Some{cap}, w, C.Payment{}, C.Above{C.Payment{}}, [], True{}, {==})

def one(+who: String, +w: Word(256n)) -> {F.total([F.Payment{who, w}]) == Some{w} : Maybe<&2, Word(256n)>}:
  +sum = F.total([F.Payment{who, w}])
  Decimal.same(256n, sum, w, (%N.add_zero(Sum.value(w)) : Decimal.exact(256n, sum, _)
    Sum.add(w, Some{Word.zero(256n)}, 0n, Lemmas.word_zero_nat(256n))))

def charge(+revoke: Bool, +who: String, +w: Word(256n), +cap: Word(256n)) ->
  {passes(F.total(Bool.pick(List<&2, F.Payment>, revoke, [], [F.Payment{who, w}])), cap) ==
    Bool.or(revoke, Nat.is_le(Sum.value(w), Sum.value(cap))) : Bool}:
  match revoke:
    case False{}:
      %Equal.sym(Maybe<&2, Word(256n)>, F.total([F.Payment{who, w}]), Some{w}, one(who, w)) :
        {passes(_, cap) == Nat.is_le(Sum.value(w), Sum.value(cap)) : Bool}
      compare(w, cap)
    case True{}:
      %Equal.sym(Bool, passes(Some{Word.zero(256n)}, cap), Nat.is_le(Sum.value(Word.zero(256n)), Sum.value(cap)), compare(Word.zero(256n), cap)) : {_ == True{} : Bool}
      %Equal.sym(Nat, Sum.value(Word.zero(256n)), 0n, Lemmas.word_zero_nat(256n)) : {Nat.is_le(_, Sum.value(cap)) == True{} : Bool}
      N.zero_le(Sum.value(cap))

def within(p: T.Payment, cap: Word(256n)) -> Bool:
  T.Payment{_, _, _, _, _, _, _, +units} = p
  I.equal_bytes(units, List.replicate(Nat, 32n, 0n)) || Nat.is_le(Sum.value(S.units(units)), Sum.value(cap))

def payment_cap(+p: T.Payment, +cap: Word(256n)) -> {passes(F.total(rows(p)), cap) == within(p, cap) : Bool}:
  T.Payment{_, _, _, _, _, _, spender, units} = p
  charge(I.equal_bytes(units, List.replicate(Nat, 32n, 0n)), "0x" ++ D.hex_encode(spender), S.units(units), cap)

def cap_for(found: Maybe<&2, R.Asset>) -> Maybe<&2, Word(256n)>:
  match found:
    case None{}: None{}
    case Some{R.Asset{_, _, _, pay, _, _}}: R.amount(pay)

def cap_match(+found: Maybe<&2, R.Asset>, +w: Word(256n)) ->
  {CP.within(found, w) == CP.under(cap_for(found), w) : Bool}:
  match found:
    case None{}: {==}
    case Some{R.Asset{_, _, _, _, _, _}}: {==}

def necessary(+m: Maybe<&2, Word(256n)>, +r: R.Rules, +id: String, +fee: Word(256n), +own: String, +ctx: Gate.Context,
    +cap: Word(256n), +hit: {cap_for(R.find(r, id)) == Some{cap} : Maybe<&2, Word(256n)>},
    ok: {Decision.amounts(m, r, id, fee, own, ctx) == True{} : Bool}) -> {passes(m, cap) == True{} : Bool}:
  match m ctx:
    case None{} _: Empty.absurd({passes(None{}, cap) == True{} : Bool}, B.false_ne_true()(ok))
    case Some{w} Gate.Context{now, quotes, code, found, verified}:
      +allowed = C.allowed(r, id, w, fee, now, quotes)
      +second = Decision.empty(Second.decide(r, id, w, code, now, own, found, verified))
      +rest = Bool.and(CP.under(R.amount(R.fee(r)), fee), CP.fiat(C.disabled(R.fiat(r)), R.fiat(r), id, R.network(r), w, fee, now, quotes))
      +under = CP.within(R.find(r, id), w)
      +all : {Bool.and(under, rest) == True{} : Bool} = (%CP.allowed_exactly(r, id, w, fee, now, quotes) : {_ == True{} : Bool}
        B.eq_true_of_and_left(allowed, second, ok))
      %Equal.sym(Bool, passes(Some{w}, cap), Nat.is_le(Sum.value(w), Sum.value(cap)), compare(w, cap)) : {_ == True{} : Bool}
      %hit : {CP.under(_, w) == True{} : Bool}
      %cap_match(R.find(r, id), w) : {_ == True{} : Bool}
      B.eq_true_of_and_left(under, rest, all)

def policy(+p: T.Payment, +r: R.Rules, +id: String, +net: String, +signer: String, +fee: Word(256n), +own: String, +ctx: Gate.Context) -> Bool:
  +facts : F.Facts = F.Facts{net, signer, R.Transfer{}, id, rows(p), fee}
  Decision.empty(Gate.check(Gate.Reasons, Some{Gate.Evidence{facts, own, []}}, r, errors => errors, _ => _ => _ => f => f(ctx)))

# The fee and second approval can still block an in-budget grant.
law approval_ceiling:
  for +p: T.Payment
  for +r: R.Rules
  for +id: String
  for +net: String
  for +signer: String
  for +fee: Word(256n)
  for +own: String
  for +ctx: Gate.Context
  for +cap: Word(256n)
  for +hit: {cap_for(R.find(r, id)) == Some{cap} : Maybe<&2, Word(256n)>}
  {passes(F.total(rows(p)), cap) == within(p, cap) : Bool} &
  ({policy(p, r, id, net, signer, fee, own, ctx) == True{} : Bool} -> {within(p, cap) == True{} : Bool})

def approval_ceiling(p, r, id, net, signer, fee, own, ctx, cap, hit):
  +facts : F.Facts = F.Facts{net, signer, R.Transfer{}, id, rows(p), fee}
  +e : Maybe<&2, Gate.Evidence> = Some{Gate.Evidence{facts, own, []}}
  +m = F.total(rows(p))
  +exact = payment_cap(p, cap)
  (exact, ok => (%exact : {_ == True{} : Bool}
    necessary(m, r, id, fee, own, ctx, cap, hit, B.eq_true_of_and_right(Allow.allowed(r, facts), Decision.amounts(m, r, id, fee, own, ctx),
      (%Decision.checks_exactly(e, r, ctx) : {_ == True{} : Bool}; ok)))))
