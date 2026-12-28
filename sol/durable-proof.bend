import Base
import ./durable.bend as D
import ./build.bend as B
import ./shape.bend as H
import ./policy.bend as P
import ./message.bend as M
import ./token.bend as T
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ../policy.bend as Policy
import ./instruction-proof.bend as I
import ../amount-word.bend as W

def pack(keys: B.Keys, tail: B.Bytes) -> B.Bytes:
  match keys:
    case Nil{}: tail
    case k <> ks: List.append(&2, Nat, k, pack(ks, tail))

def compute(b: H.Budget, +index: Nat, tail: B.Bytes) -> B.Bytes:
  match b:
    case H.Default{}: tail
    case H.Limit{n}: index <> 0n <> 5n <> 2n <> List.append(&2, Nat, List.reverse(&2, Nat, W.octets(4n, n, [])), tail)
    case H.Priced{n, price}:
      rate : B.Bytes = index <> 0n <> 9n <> 3n <> List.append(&2, Nat, List.reverse(&2, Nat, W.octets(8n, price, [])), tail)
      index <> 0n <> 5n <> 2n <> List.append(&2, Nat, List.reverse(&2, Nat, W.octets(4n, n, [])), rate)

def number(b: H.Budget) -> Nat:
  match b:
    case H.Default{}: 0n
    case H.Limit{_}: 1n
    case H.Priced{_, _}: 2n

def create_empty(c: H.Creation) -> Bool:
  match c:
    case H.Create{}: True{}
    case _: False{}

def encode(+payer: B.Bytes, +nonce: B.Bytes, +value: B.Bytes, p: D.Payment, +b: H.Budget) -> B.Bytes:
  match p:
    case D.Sol{to, le}:
      +k = number(b)
      +has = Nat.is_lt(0n, k)
      tail : B.Keys = Bool.pick(B.Keys, has, [H.compute(), value], [value])
      send : B.Bytes = 3n <> 2n <> 0n <> 2n <> 12n <> 2n <> 0n <> 0n <> 0n <> List.append(&2, Nat, le, [])
      ix : B.Bytes = (2n+k) <> 3n <> 3n <> 1n <> 4n <> 0n <> 4n <> 4n <> 0n <> 0n <> 0n <> compute(b, 5n, send)
      1n <> 0n <> Bool.pick(Nat, has, 3n, 2n) <> Bool.pick(Nat, has, 6n, 5n) <>
        pack(payer <> nonce <> to <> List.replicate(Nat, 32n, 0n) <> D.sysvar() <> tail, ix)
    case D.Spl{src, dst, mint, owner, units, decimals, +c}:
      +k = number(b)
      +has = Nat.is_lt(0n, k)
      +ata = H.creates(c)
      +i = Bool.pick(Nat, ata, 10n, 9n)
      +n = Bool.pick(Nat, has, 1n+i, i)
      +tail : B.Keys = Bool.pick(B.Keys, has, [H.compute(), value], [value])
      keys : B.Keys = payer <> nonce <> src <> dst <> mint <> owner <> T.program() <> List.replicate(Nat, 32n, 0n) <> D.sysvar() <> Bool.pick(B.Keys, ata, H.associated() <> tail, tail)
      +send : B.Bytes = 6n <> 4n <> 2n <> 4n <> 3n <> 0n <> 10n <> 12n <> List.append(&2, Nat, units, [decimals])
      data : B.Bytes = Bool.pick(B.Bytes, create_empty(c), 0n <> send, 1n <> 1n <> send)
      rest : B.Bytes = Bool.pick(B.Bytes, ata, 9n <> 6n <> 0n <> 3n <> 5n <> 4n <> 7n <> 6n <> data, send)
      ix : B.Bytes = Bool.pick(Nat, ata, 3n+k, 2n+k) <> 7n <> 3n <> 1n <> 8n <> 0n <> 4n <> 4n <> 0n <> 0n <> 0n <> compute(b, i, rest)
      1n <> 0n <> Nat.sub(n, 4n) <> n <> pack(keys, ix)

def layout(+payer: B.Bytes, +nonce: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget) ->
    {D.message(payer, nonce, value, p, b) == encode(payer, nonce, value, p, b) : B.Bytes}:
  match p b:
    case D.Sol{_, _} H.Default{}: {==}
    case D.Sol{_, _} H.Limit{_}: {==}
    case D.Sol{_, _} H.Priced{_, _}: {==}
    case D.Spl{_, _, _, _, _, _, H.Existing{}} H.Default{}: {==}
    case D.Spl{_, _, _, _, _, _, H.Existing{}} H.Limit{_}: {==}
    case D.Spl{_, _, _, _, _, _, H.Existing{}} H.Priced{_, _}: {==}
    case D.Spl{_, _, _, _, _, _, H.Create{}} H.Default{}: {==}
    case D.Spl{_, _, _, _, _, _, H.Create{}} H.Limit{_}: {==}
    case D.Spl{_, _, _, _, _, _, H.Create{}} H.Priced{_, _}: {==}
    case D.Spl{_, _, _, _, _, _, H.Idempotent{}} H.Default{}: {==}
    case D.Spl{_, _, _, _, _, _, H.Idempotent{}} H.Limit{_}: {==}
    case D.Spl{_, _, _, _, _, _, H.Idempotent{}} H.Priced{_, _}: {==}

def expected(+net: String, payer: B.Bytes, p: D.Payment, cost: Word(256n)) -> F.Facts:
  match p:
    case D.Sol{to, le}: F.Facts{net, M.address(payer), R.Transfer{}, net ++ ":native", [P.payment(to, le)], cost}
    case D.Spl{_, _, mint, owner, le, _, _}: F.Facts{net, M.address(payer), R.Transfer{}, net ++ (":spl:" ++ M.address(mint)), [P.payment(owner, le)], cost}

def billed(cost: Word(256n), result: P.Decision) -> Type:
  match result:
    case Fail{_}: Empty
    case Done{P.Accepted{_, F.Facts{_, _, _, _, _, fee}, _, _}}: {cost == fee : Word(256n)}

def committed(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +msg: B.Bytes, +a: D.Approved) -> Type:
  &p: D.Payment -> &b: H.Budget -> &cost: Word(256n) ->
  {a == D.Approved{payer, account, value, p, b, cost, msg} : D.Approved} &
  {D.valid(payer, account, value, p, b) == True{} : Bool} &
  {D.preimage(a) == msg : B.Bytes} &
  {msg == encode(payer, account, value, p, b) : B.Bytes} &
  {D.facts(net, a) == expected(net, payer, p, cost) : F.Facts} &
  billed(cost, D.embedded(net, payer, value, p, b))

# A matching transfer suffix alone permits a second advance or a different authority.
law commitment:
  for +accounts: P.Accounts
  for +net: String
  for +payer: B.Bytes
  for +account: B.Bytes
  for +value: B.Bytes
  for +msg: B.Bytes
  for +a: D.Approved
  for success: {D.decide(accounts, net, payer, account, value, msg) == Done{a} : D.Decision}
  committed(net, payer, account, value, msg, a)

# A nonce value can also be supplied as a recent hash. Neither hash text nor the network separates the modes.
law separation:
  for +accounts: P.Accounts
  for +net: String
  for +payer: B.Bytes
  for +account: B.Bytes
  for +value: B.Bytes
  for +msg: B.Bytes
  for +other: P.Accounts
  for +network: String
  for +key: B.Bytes
  for +a: D.Approved
  for +r: P.Accepted
  for +main: Bool
  for +token: Bool
  for +selected: Bool
  for +asset: Bool
  for +signer: String
  for +text: String
  for +id: String
  for +payload: String
  ({D.decide(accounts, net, payer, account, value, msg) == Done{a} : D.Decision} -> {D.recent(other, network, msg, key) != Done{r} : P.Decision}) &
  {Policy.frame(Policy.Request{D.scope(True{}, main, token), signer, text}) != Policy.frame(Policy.Request{D.scope(False{}, selected, asset), id, payload}) : String}

def ok(net: String, payer: B.Bytes, account: B.Bytes, value: B.Bytes, msg: B.Bytes, result: D.Decision) -> Type:
  match result:
    case Fail{_}: Unit
    case Done{a}: committed(net, payer, account, value, msg, a)

def accepted(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +msg: B.Bytes, +p: D.Payment, +b: H.Budget, +cost: Word(256n),
    bill: billed(cost, D.embedded(net, payer, value, p, b)),
    valid: {D.valid(payer, account, value, p, b) == True{} : Bool}, same: {msg == encode(payer, account, value, p, b) : B.Bytes}) ->
    committed(net, payer, account, value, msg, D.Approved{payer, account, value, p, b, cost, msg}):
  match p:
    case D.Sol{to, units}: (D.Sol{to, units}, (b, (cost, ({==}, (valid, ({==}, (same, ({==}, bill))))))))
    case D.Spl{s, d, m, o, u, n, c}: (D.Spl{s, d, m, o, u, n, c}, (b, (cost, ({==}, (valid, ({==}, (same, ({==}, bill))))))))

def charged(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +msg: B.Bytes, +p: D.Payment, +b: H.Budget, +result: P.Decision,
    eq: {D.embedded(net, payer, value, p, b) == result : P.Decision},
    valid: {D.valid(payer, account, value, p, b) == True{} : Bool}, same: {msg == encode(payer, account, value, p, b) : B.Bytes}) ->
    ok(net, payer, account, value, msg, D.accept(result, payer, account, value, p, b, msg)):
  match result:
    case Fail{_}: Unit{}
    case Done{P.Accepted{_, F.Facts{_, _, _, _, _, +cost}, _, _}}:
      accepted(net, payer, account, value, msg, p, b, cost, (%Equal.sym(P.Decision, D.embedded(net, payer, value, p, b), result, eq) : billed(cost, _); {==}), valid, same)

def guarded(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +msg: B.Bytes, +p: D.Payment, +b: H.Budget, +test: Bool,
    +h: {Bool.and(M.same(msg, D.message(payer, account, value, p, b)), D.valid(payer, account, value, p, b)) == test : Bool}) ->
    ok(net, payer, account, value, msg, D.confirm(test, net, payer, account, value, p, b, msg)):
  match test:
    case False{}: Unit{}
    case True{}:
      +built = D.message(payer, account, value, p, b)
      +valid = D.valid(payer, account, value, p, b)
      same = I.lists.equal(msg, built, I.and.left(M.same(msg, built), valid, h))
      charged(net, payer, account, value, msg, p, b, D.embedded(net, payer, value, p, b), {==}, I.and.right(M.same(msg, built), valid, h),
        Equal.trans(B.Bytes, msg, built, encode(payer, account, value, p, b), same, layout(payer, account, value, p, b)))

def decided(+mark: Bool, +accounts: P.Accounts, +net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +msg: B.Bytes, +xs: B.Bytes) ->
    ok(net, payer, account, value, msg, Bool.pick(Unit -> D.Decision, mark, _ => D.candidate(accounts, net, payer, account, value, msg, xs), _ => Fail{"Expected a leading nonce advance"})(Unit{})):
  match mark:
    case False{}: Unit{}
    case True{}:
      +b = H.budget(xs)
      +p = D.read(accounts, msg, D.skip(b, xs))
      guarded(net, payer, account, value, msg, p, b, M.same(msg, D.message(payer, account, value, p, b)) && D.valid(payer, account, value, p, b), {==})

def commitment(accounts, net, payer, account, value, msg, a, success):
  %success : ok(net, payer, account, value, msg, _)
  decided(D.marked(D.body(msg)), accounts, net, payer, account, value, msg, List.drop(&2, Nat, D.body(msg), 11n))

def failed(-A: Data, r: Result<&2, &2, String, A>) -> Type:
  match r:
    case Fail{_}: Unit
    case Done{_}: Empty

def disjoint(+mark: Bool, +durable: D.Decision, +recent: P.Decision, +a: D.Approved, +r: P.Accepted) ->
    {Bool.pick(Unit -> D.Decision, mark, _ => durable, _ => Fail{"Expected a leading nonce advance"})(Unit{}) == Done{a} : D.Decision} ->
    {Bool.pick(Unit -> P.Decision, mark, _ => Fail{"Expected --nonce ACCOUNT for a durable transfer"}, _ => recent)(Unit{}) != Done{r} : P.Decision}:
  match mark:
    case True{}: _ => h => (%h : failed(P.Accepted, _); Unit{})
    case False{}: h => _ => (%h : failed(D.Approved, _); Unit{})

def tag(s: String) -> Type:
  match s:
    case SCon{'n', _}: Unit
    case _: Empty

def domains(+main: Bool, +token: Bool, +selected: Bool, +asset: Bool, +signer: String, +text: String, +id: String, +payload: String) ->
    {Policy.frame(Policy.Request{D.scope(True{}, main, token), signer, text}) != Policy.frame(Policy.Request{D.scope(False{}, selected, asset), id, payload}) : String}:
  match selected:
    case True{}: h => (%h : tag(String.drop(_, 18n)); Unit{})
    case False{}: h => (%h : tag(String.drop(_, 18n)); Unit{})

def separation(accounts, net, payer, account, value, msg, other, network, key, a, r, main, token, selected, asset, signer, text, id, payload):
  +ix = D.body(msg)
  (disjoint(D.marked(ix), D.candidate(accounts, net, payer, account, value, msg, List.drop(&2, Nat, ix, 11n)), P.decide(other, network, msg, key), a, r),
   domains(main, token, selected, asset, signer, text, id, payload))
