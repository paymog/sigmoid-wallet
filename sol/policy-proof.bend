import Base
import ./address.bend as Address
import ./shape.bend as H
import ./policy.bend as P
import ./message.bend as M
import ./build.bend as B
import ./request-spec.bend as S
import ./request-proof.bend as Request
import ./token.bend as T
import ./instruction-proof.bend as I
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ../amount-word.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int
import ../amount-ratio.bend as Ratio
import ../spend/quote-proof.bend as Q
import ../spend/sum-proof.bend as L
import ../spend/decimal-proof.bend as Decimal

def widen(amount: Int.U64) -> Word(256n):
  Int.U64{word} = amount
  Amount.join(64n, 192n, word, Word.zero(192n))

def expected(key: B.Bytes, units: B.Bytes) -> F.Payment:
  F.Payment{M.address(key), widen(M.amount.word(units))}

def covers(rows: List<&2, M.Transfer>, -xs: List<&2, F.Payment>) -> Type:
  match rows:
    case Nil{}:
      {xs == [] : List<&2, F.Payment>}
    case M.Transfer{key, units} <> rest:
      &tail: List<&2, F.Payment> -> {xs == expected(key, units) <> tail : List<&2, F.Payment>} & covers(rest, tail)

def all_rows(+rows: List<&2, M.Transfer>) -> covers(rows, P.payments(rows)):
  match rows:
    case Nil{}:
      {==}
    case M.Transfer{_, _} <> +rest:
      (P.payments(rest), ({==}, all_rows(rest)))

# Q.result gives the exact ceiling on success and the overflow test on refusal.
law priority_exact:
  for +limit: Word(256n)
  for +price: Word(256n)
  for +result: Maybe<&2, Word(256n)>
  for got: {Ratio.convert(256n, limit, price, Int.Int.bits(256n, 1000000n)) == result : Maybe<&2, Word(256n)>}
  Q.result(256n, Nat.mul(Word.to_nat(256n, limit), Word.to_nat(256n, price)), Word.to_nat(256n, Int.Int.bits(256n, 1000000n)), result)

def priority_exact(limit, price, result, got):
  %got : Q.result(256n, Nat.mul(Word.to_nat(256n, limit), Word.to_nat(256n, price)), Word.to_nat(256n, Int.Int.bits(256n, 1000000n)), _)
  Q.conversion(256n, limit, price, Int.Int.bits(256n, 1000000n))

def add_same(+base: Word(256n), +rest: Maybe<&2, Word(256n)>) ->
  {Maybe.bind(&2, Word(256n), Word(256n), rest, extra => Int.Int.checked(256n, Int.Int.add_ov(256n, False{}, base, extra))) == F.add(base, rest) : Maybe<&2, Word(256n)>}:
  match rest:
    case None{}: {==}
    case Some{_}: {==}

def summed(+base: Word(256n), +rent: Word(256n), +tip: Word(256n), +total: Word(256n),
  got: {H.sum(base, rent, tip) == Some{total} : Maybe<&2, Word(256n)>}) ->
  {L.value(total) == Nat.add(L.value(base), Nat.add(L.value(rent), L.value(tip))) : Nat}:
  %got : Decimal.exact(256n, _, Nat.add(L.value(base), Nat.add(L.value(rent), L.value(tip))))
  %Equal.sym(Maybe<&2, Word(256n)>, H.sum(base, rent, tip), F.add(base, F.add(rent, Some{tip})), add_same(base, F.add(rent, Some{tip}))) : Decimal.exact(256n, _, Nat.add(L.value(base), Nat.add(L.value(rent), L.value(tip))))
  L.add(base, F.add(rent, Some{tip}), Nat.add(L.value(rent), L.value(tip)), L.add(rent, Some{tip}, L.value(tip), {==}))

def tip_spec(b: H.Budget, result: Maybe<&2, Word(256n)>) -> Type:
  match b:
    case H.Default{}: {Some{Word.zero(256n)} == result : Maybe<&2, Word(256n)>}
    case H.Limit{_}: {Some{Word.zero(256n)} == result : Maybe<&2, Word(256n)>}
    case H.Priced{limit, price}:
      {Ratio.convert(256n, Amount.join(32n, 224n, limit, Word.zero(224n)), Amount.join(64n, 192n, price, Word.zero(192n)),
        Int.Int.bits(256n, 1000000n)) == result : Maybe<&2, Word(256n)>}

def charged(+b: H.Budget, +result: Maybe<&2, Word(256n)>, got: {H.surcharge(b) == result : Maybe<&2, Word(256n)>}) -> tip_spec(b, result):
  match b:
    case H.Default{}: got
    case H.Limit{_}: got
    case H.Priced{_, _}: got

def creation_count(c: H.Creation) -> Nat:
  match c:
    case H.Existing{}: 0n
    case H.Create{}: 1n
    case H.Idempotent{}: 1n

def account_cost(+c: H.Creation) -> {H.creates(c) == Nat.is_eq(creation_count(c), 1n) : Bool}:
  match c:
    case H.Existing{}: {==}
    case H.Create{}: {==}
    case H.Idempotent{}: {==}

def fee(base: Word(256n), c: H.Creation, b: H.Budget, cost: Word(256n), x: P.Extra) -> Type:
  match x:
    case P.Plain{}:
      {c == H.Existing{} : H.Creation} & {b == H.Default{} : H.Budget} & {cost == base : Word(256n)}
    case P.Policy{tip, account}:
      tip_spec(b, Some{tip}) & {H.creates(c) == Nat.is_eq(creation_count(c), 1n) : Bool} & {account == H.rent(H.creates(c)) : Word(256n)} &
      {L.value(cost) == Nat.add(L.value(base), Nat.add(L.value(account), L.value(tip))) : Nat}

def ok(post: P.Accepted -> Type, result: P.Decision) -> Type:
  match result:
    case Fail{_}: Unit
    case Done{a}: post(a)

def Give(base: Word(256n), post: P.Accepted -> Type, c: H.Creation, b: H.Budget, scope: String, facts: Word(256n) -> F.Facts, lines: P.Review) -> Type:
  @+cost:Word(256n) -> @+x:P.Extra -> fee(base, c, b, cost, x) -> post(P.Accepted{scope, facts(cost), lines, x})

def total(+base: Word(256n), -post: P.Accepted -> Type, +c: H.Creation, +b: H.Budget, +scope: String, -facts: Word(256n) -> F.Facts, +lines: P.Review,
    +tip: Word(256n), h: tip_spec(b, Some{tip}), +r: Maybe<&2, Word(256n)>,
    eq: {H.sum(base, H.rent(H.creates(c)), tip) == r : Maybe<&2, Word(256n)>}, give: Give(base, post, c, b, scope, facts, lines)) ->
    ok(post, P.total(r, scope, facts, lines, P.Policy{tip, H.rent(H.creates(c))})):
  match r:
    case None{}: Unit{}
    case Some{+cost}:
      give(cost, P.Policy{tip, H.rent(H.creates(c))}, (h, (account_cost(c), ({==}, summed(base, H.rent(H.creates(c)), tip, cost, eq)))))

def charge(+base: Word(256n), -post: P.Accepted -> Type, +c: H.Creation, +b: H.Budget, +scope: String, -facts: Word(256n) -> F.Facts, +lines: P.Review,
    +r: Maybe<&2, Word(256n)>, h: tip_spec(b, r), give: Give(base, post, c, b, scope, facts, lines)) ->
    ok(post, P.charge(r, base, H.rent(H.creates(c)), scope, facts, lines)):
  match r:
    case None{}: Unit{}
    case Some{+tip}:
      total(base, post, c, b, scope, facts, lines, tip, h, H.sum(base, H.rent(H.creates(c)), tip), {==}, give)

def simple(ok: Bool, c: H.Creation, b: H.Budget) -> Type:
  match ok:
    case False{}: Unit
    case True{}: {c == H.Existing{} : H.Creation} & {b == H.Default{} : H.Budget}

def basic(+c: H.Creation, +b: H.Budget) -> simple(H.basic(c, b), c, b):
  match c b:
    case H.Existing{} H.Default{}: ({==}, {==})
    case H.Existing{} H.Limit{_}: Unit{}
    case H.Existing{} H.Priced{_, _}: Unit{}
    case H.Create{} _: Unit{}
    case H.Idempotent{} _: Unit{}

def bill(+small: Bool, +base: Word(256n), -post: P.Accepted -> Type, +c: H.Creation, +b: H.Budget, +scope: String, -facts: Word(256n) -> F.Facts, +lines: P.Review,
    h: simple(small, c, b), give: Give(base, post, c, b, scope, facts, lines)) -> ok(post, P.bill(small, base, c, b, scope, facts, lines)):
  match small:
    case True{}:
      (hc, hb) = h
      give(base, P.Plain{}, (hc, (hb, {==})))
    case False{}: charge(base, post, c, b, scope, facts, lines, H.surcharge(b), charged(b, H.surcharge(b), {==}), give)

def finish(-post: P.Accepted -> Type, +c: H.Creation, +b: H.Budget, +scope: String, -facts: Word(256n) -> F.Facts, +lines: P.Review,
    give: Give(H.fee(), post, c, b, scope, facts, lines)) -> ok(post, P.finish(c, b, scope, facts, lines)):
  bill(H.basic(c, b), H.fee(), post, c, b, scope, facts, lines, basic(c, b), give)

def shape(msg: B.Bytes, payer: B.Bytes, b: H.Budget, rows: List<&2, M.Transfer>) -> Type:
  ({b == H.Default{} : H.Budget} & S.message(msg, payer, rows)) |
  (&v0: Bool -> &ro: Nat -> &n: Nat -> &data: B.Bytes -> &i: Nat -> &k: Nat -> &tail: B.Bytes ->
    {H.program(ro, n, data, i) == True{} : Bool} &
    {msg == H.prefix(v0, 1n <> 0n <> ro <> n <> List.append(&2, Nat, data, Nat.add(H.count(b), k) <> H.instructions(b, i, tail))) : B.Bytes} &
    S.message(H.prefix(v0, 1n <> 0n <> ro <> n <> List.append(&2, Nat, data, k <> tail)), payer, rows))

def native(msg: B.Bytes, payer: B.Bytes, net: String, a: P.Accepted) -> Type:
  &rows: List<&2, M.Transfer> -> &b: H.Budget -> &xs: List<&2, F.Payment> -> &cost: Word(256n) -> &lines: List<&2, String> -> &x: P.Extra ->
    {a == P.Accepted{net, F.Facts{net, M.address(payer), R.Transfer{}, net ++ ":native", xs, cost}, P.NativeLines{lines, rows, b}, x} : P.Accepted} &
    shape(msg, payer, b, rows) & {msg == H.canonical(msg, payer, rows, b) : B.Bytes} &
    S.rendered(rows, lines) & covers(rows, xs) & fee(H.fee(), H.Existing{}, b, cost, x)

def shown(rows: B.Rows, request: Result<&2, &2, String, M.Request>) -> Type:
  match request:
    case Fail{_}: Unit
    case Done{M.Request{_, _, lines}}: S.rendered(rows, lines)

def shown_lines(+msg: B.Bytes, +rows: B.Rows, +text: String, +ls: Maybe<&2, List<&2, String>>, h: Request.lines.ok(rows, ls)) ->
    shown(rows, M.request.lines(msg, text, ls)):
  match ls:
    case None{}: Unit{}
    case Some{_}: h

def shown_signer(+msg: B.Bytes, +rows: B.Rows, +addr: Maybe<&2, String>) -> shown(rows, M.request.signer(msg, addr, rows)):
  match addr:
    case None{}: Unit{}
    case Some{text}: shown_lines(msg, rows, text, M.lines(rows), Request.lines.exact(rows))

def rendered(+r: Result<&2, &2, String, M.Request>, +net: String, +msg: B.Bytes, +payer: B.Bytes, +rows: B.Rows, +b: H.Budget,
    h: shape(msg, payer, b, rows), canonical: {msg == H.canonical(msg, payer, rows, b) : B.Bytes}, display: shown(rows, r)) ->
    ok(a => native(msg, payer, net, a), P.rendered(r, net, payer, rows, b)):
  match r:
    case Fail{_}: Unit{}
    case Done{M.Request{_, _, +lines}}:
      finish(a => native(msg, payer, net, a), H.Existing{}, b, net, cost => P.native(net, M.address(payer), rows, cost), P.NativeLines{lines, rows, b},
        +cost => +x => proof => (rows, (b, (P.payments(rows), (cost, (lines, (x, ({==}, (h, (canonical, (display, (all_rows(rows), proof))))))))))))

def guarded(+valid: Bool, +net: String, +msg: B.Bytes, +payer: B.Bytes, +rows: B.Rows, +b: H.Budget,
    h: shape(msg, payer, b, rows), check: {Bool.and(M.same(msg, H.canonical(msg, payer, rows, b)),
      P.valid(rows, payer) && P.fits(B.total(rows), H.fees(H.Existing{}, b))) == valid : Bool}) ->
    ok(a => native(msg, payer, net, a), P.guarded(valid, msg, net, payer, rows, b)):
  match valid:
    case False{}: Unit{}
    case True{}:
      +expected = H.canonical(msg, payer, rows, b)
      same = I.and.left(M.same(msg, expected), P.valid(rows, payer) && P.fits(B.total(rows), H.fees(H.Existing{}, b)), check)
      rendered(M.request(msg, payer, rows), net, msg, payer, rows, b, h, I.lists.equal(msg, expected, same), shown_signer(msg, rows, Address.render(payer)))

def parsed(+r: Result<&2, &2, String, B.Rows>, +net: String, +msg: B.Bytes, +payer: B.Bytes, +b: H.Budget,
    h: S.holds(rows => shape(msg, payer, b, rows), r)) -> ok(a => native(msg, payer, net, a), P.parsed(r, net, msg, payer, b)):
  match r:
    case Fail{_}: Unit{}
    case Done{+rows}:
      guarded(M.same(msg, H.canonical(msg, payer, rows, b)) && (P.valid(rows, payer) && P.fits(B.total(rows), H.fees(H.Existing{}, b))), net, msg, payer, rows, b, h, {==})

def plain(+net: String, +msg: B.Bytes, +payer: B.Bytes) ->
    ok(a => native(msg, payer, net, a), P.parsed(M.parse(msg, payer), net, msg, payer, H.Default{})):
  parsed(M.parse(msg, payer), net, msg, payer, H.Default{},
    Request.lift(rows => S.message(msg, payer, rows), rows => shape(msg, payer, H.Default{}, rows), M.parse(msg, payer),
      Request.parse.exact(msg, payer), rows => h => Inl{({==}, h)}))

def reconstructed(+valid: Bool, +v0: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +b: H.Budget, +k: Nat, +tail: B.Bytes,
    +net: String, +msg: B.Bytes, +payer: B.Bytes, program: {H.program(ro, n, data, i) == True{} : Bool},
    equal: {M.same(msg, H.extended(H.Layout{v0, ro, n, data, i, b, k, tail})) == valid : Bool}) ->
    ok(a => native(msg, payer, net, a), P.reconstructed(valid, H.Layout{v0, ro, n, data, i, b, k, tail}, net, msg, payer)):
  match valid:
    case False{}: Unit{}
    case True{}:
      +x : H.Native = H.Layout{v0, ro, n, data, i, b, k, tail}
      +body = H.plain(x)
      parsed(M.parse(body, payer), net, msg, payer, b,
        Request.lift(rows => S.message(body, payer, rows), rows => shape(msg, payer, b, rows), M.parse(body, payer),
          Request.parse.exact(body, payer), rows => h => Inr{(v0, (ro, (n, (data, (i, (k, (tail, (program, (I.lists.equal(msg, H.extended(x), equal), h)))))))))}))

def select(+valid: Bool, +v0: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +b: H.Budget, +k: Nat, +tail: B.Bytes,
    +net: String, +msg: B.Bytes, +payer: B.Bytes, program: {H.program(ro, n, data, i) == valid : Bool}) ->
    ok(a => native(msg, payer, net, a), P.select(valid, H.Layout{v0, ro, n, data, i, b, k, tail}, net, msg, payer)):
  match valid:
    case False{}: plain(net, msg, payer)
    case True{}:
      reconstructed(M.same(msg, H.extended(H.Layout{v0, ro, n, data, i, b, k, tail})), v0, ro, n, data, i, b, k, tail, net, msg, payer, program, {==})

def sol(+candidate: Maybe<&2, H.Native>, +net: String, +msg: B.Bytes, +payer: B.Bytes) ->
    ok(a => native(msg, payer, net, a), P.sol(candidate, net, msg, payer)):
  match candidate:
    case None{}: plain(net, msg, payer)
    case Some{H.Layout{v0, ro, n, data, i, b, k, tail}}: select(H.program(ro, n, data, i), v0, ro, n, data, i, b, k, tail, net, msg, payer, {==})

# A second key left behind after retargeting its instruction is not a valid account table.
law decided_native:
  for +msg: B.Bytes
  for +payer: B.Bytes
  for +net: String
  for +a: P.Accepted
  for success: {P.decide(P.Sol{}, net, msg, payer) == Done{a} : P.Decision}
  native(msg, payer, net, a)

def decided_native(msg, payer, net, a, success):
  %success : ok(v => native(msg, payer, net, v), _)
  sol(H.layout(msg), net, msg, payer)

def token(msg: B.Bytes, payer: B.Bytes, net: String, source: B.Bytes, dest: B.Bytes, a: P.Accepted) -> Type:
  &block: B.Bytes -> &units: B.Bytes -> &decimals: Nat -> &c: H.Creation -> &b: H.Budget -> &cost: Word(256n) -> &x: P.Extra ->
    {msg == H.token_message(T.Checked{payer, source, dest, H.mint(msg), H.owner(msg), block, units, decimals}, c, b) : B.Bytes} &
    {a == P.Accepted{net ++ ":spl", F.Facts{net, M.address(payer), R.Transfer{}, net ++ (":spl:" ++ M.address(H.mint(msg))), [expected(H.owner(msg), units)], cost},
      P.TokenLines{T.Checked{payer, source, dest, H.mint(msg), H.owner(msg), block, units, decimals}}, x} : P.Accepted} & fee(H.fee(), c, b, cost, x)

def verified(+valid: Bool, +net: String, +msg: B.Bytes, +payer: B.Bytes, +source: B.Bytes, +dest: B.Bytes, +block: B.Bytes,
    +units: B.Bytes, +decimals: Nat, +c: H.Creation, +b: H.Budget,
    h: {M.same(msg, H.token_message(T.Checked{payer, source, dest, H.mint(msg), H.owner(msg), block, units, decimals}, c, b)) == valid : Bool}) ->
    ok(a => token(msg, payer, net, source, dest, a), P.verified(valid, net, payer, T.Checked{payer, source, dest, H.mint(msg), H.owner(msg), block, units, decimals}, c, b)):
  match valid:
    case False{}: Unit{}
    case True{}:
      +t : T.Transfer = T.Checked{payer, source, dest, H.mint(msg), H.owner(msg), block, units, decimals}
      finish(a => token(msg, payer, net, source, dest, a), c, b, net ++ ":spl", cost => P.spl(net, M.address(payer), t, cost), P.TokenLines{t},
        +cost => +x => proof => (block, (units, (decimals, (c, (b, (cost, (x, (I.lists.equal(msg, H.token_message(t, c, b), h), ({==}, proof)))))))))
      )

def spl(+r: Result<&2, &2, String, H.Fields>, +net: String, +msg: B.Bytes, +payer: B.Bytes, +source: B.Bytes, +dest: B.Bytes) ->
    ok(a => token(msg, payer, net, source, dest, a), P.token(r, net, msg, payer, source, dest)):
  match r:
    case Fail{_}: Unit{}
    case Done{H.Fields{block, units, decimals, c, b}}:
      t : T.Transfer = T.Checked{payer, source, dest, H.mint(msg), H.owner(msg), block, units, decimals}
      verified(M.same(msg, H.token_message(t, c, b)), net, msg, payer, source, dest, block, units, decimals, c, b, {==})

def accepted(-post: P.Accepted -> Type, +r: P.Decision, +a: P.Accepted, h: ok(post, r), e: {r == Done{a} : P.Decision}) -> post(a):
  %e : ok(post, _)
  h

law decided_token:
  for +msg: B.Bytes
  for +payer: B.Bytes
  for +net: String
  for +source: B.Bytes
  for +dest: B.Bytes
  for +a: P.Accepted
  for success: {P.decide(P.Spl{source, dest}, net, msg, payer) == Done{a} : P.Decision}
  token(msg, payer, net, source, dest, a)

def decided_token(msg, payer, net, source, dest, a, success):
  accepted(v => token(msg, payer, net, source, dest, v), P.decide(P.Spl{source, dest}, net, msg, payer), a,
    spl(H.fields(msg, payer), net, msg, payer, source, dest), success)
