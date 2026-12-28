import Base
import ./durable.bend as D
import ./build.bend as B
import ./policy.bend as P
import ./shape.bend as H
import ./message.bend as M
import ./token.bend as T
import ./address.bend as A
import ./native-complete-proof.bend as N
import ./native-layout-proof.bend as L
import ./prepare-proof.bend as S
import ./durable-read-proof.bend as Read
import ./returned-proof.bend as R

# H.validate checks only the supplied owner, amount and classic program, not the wire or the decision.
def payable(+payer: B.Bytes, +value: B.Bytes, payment: D.Payment, +b: H.Budget, fee: Word(256n)) -> Type:
  match payment:
    case D.Sol{+to, +le}:
      &tip: Word(256n) -> &rent: Word(256n) -> &signer: String -> &lines: List<&2, String> ->
      L.unique(payer, [to], b) &
      {P.valid([M.Transfer{to, le}], payer) == True{} : Bool} &
      {H.fees(H.Existing{}, b) == Some{H.Fees{tip, rent, fee}} : Maybe<&2, H.Fees>} &
      {P.fits(B.total([M.Transfer{to, le}]), H.fees(H.Existing{}, b)) == True{} : Bool} &
      {A.render(payer) == Some{signer} : Maybe<&2, String>} &
      {M.lines([M.Transfer{to, le}]) == Some{lines} : Maybe<&2, List<&2, String>>}
    case D.Spl{_, _, _, owner, +le, +n, +c}:
      &tip: Word(256n) -> &rent: Word(256n) ->
      {H.fees(c, b) == Some{H.Fees{tip, rent, fee}} : Maybe<&2, H.Fees>} &
      {H.validate(payer, owner, le, value, n, c, b) == Done{H.Fields{value, le, n, c, b}} : Result<&2, &2, String, H.Fields>}

# Even a positive u64 can exceed the payer's range once the signature fee is added.
law complete:
  for +net: String
  for +payer: B.Bytes
  for +account: B.Bytes
  for +value: B.Bytes
  for +payment: D.Payment
  for +budget: H.Budget
  for +fee: Word(256n)
  for +widths: Read.widths(payer, account, value, payment)
  for valid: {D.valid(payer, account, value, payment, budget) == True{} : Bool}
  for payable: payable(payer, value, payment, budget, fee)
  {D.decide(D.accounts(payment), net, payer, account, value, D.message(payer, account, value, payment, budget)) ==
    Done{D.Approved{payer, account, value, payment, budget, fee, D.message(payer, account, value, payment, budget)}} : D.Decision}

def header(+to: B.Bytes, +b: H.Budget) -> L.header([to], b):
  match b:
    case H.Default{}: {==}
    case H.Limit{_}: {==}
    case H.Priced{_, _}: {==}

def count(+b: H.Budget) -> {Nat.is_lt(Nat.add(H.count(b), 1n), 128n) == True{} : Bool}:
  match b:
    case H.Default{}: {==}
    case H.Limit{_}: {==}
    case H.Priced{_, _}: {==}

def charged(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +fee: Word(256n), +msg: B.Bytes) -> Type:
  {D.accept(D.embedded(net, payer, value, p, b), payer, account, value, p, b, msg) == Done{D.Approved{payer, account, value, p, b, fee, msg}} : D.Decision}

def native(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +to: B.Bytes, +le: B.Bytes, +b: H.Budget, +fee: Word(256n), +msg: B.Bytes,
    +tip: Word(256n), +rent: Word(256n), +lines: List<&2, String>,
    h: N.native(net, payer, [M.Transfer{to, le}], b, lines, H.Fees{tip, rent, fee}, D.embedded(net, payer, value, D.Sol{to, le}, b))) ->
    charged(net, payer, account, value, D.Sol{to, le}, b, fee, msg):
  (+extra, eq) = h
  +pay : D.Payment = D.Sol{to, le}
  +rows : B.Rows = [M.Transfer{to, le}]
  +answer : P.Decision = Done{P.Accepted{net, P.native(net, M.address(payer), rows, fee), P.NativeLines{lines, rows, b}, extra}}
  %Equal.sym(P.Decision, D.embedded(net, payer, value, pay, b), answer, eq) :
    {D.accept(_, payer, account, value, pay, b, msg) == Done{D.Approved{payer, account, value, pay, b, fee, msg}} : D.Decision}
  {==}

def token(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +src: B.Bytes, +dst: B.Bytes, +mint: B.Bytes, +owner: B.Bytes,
    +le: B.Bytes, +n: Nat, +c: H.Creation, +b: H.Budget, +fee: Word(256n), +msg: B.Bytes, +tip: Word(256n), +rent: Word(256n),
    h: S.intended(net, payer, T.Checked{payer, src, dst, mint, owner, value, le, n}, H.Fees{tip, rent, fee},
      D.embedded(net, payer, value, D.Spl{src, dst, mint, owner, le, n, c}, b))) ->
    charged(net, payer, account, value, D.Spl{src, dst, mint, owner, le, n, c}, b, fee, msg):
  (+extra, eq) = h
  +pay : D.Payment = D.Spl{src, dst, mint, owner, le, n, c}
  +t : T.Transfer = T.Checked{payer, src, dst, mint, owner, value, le, n}
  +answer : P.Decision = Done{P.Accepted{net ++ ":spl", P.spl(net, M.address(payer), t, fee), P.TokenLines{t}, extra}}
  %Equal.sym(P.Decision, D.embedded(net, payer, value, pay, b), answer, eq) :
    {D.accept(_, payer, account, value, pay, b, msg) == Done{D.Approved{payer, account, value, pay, b, fee, msg}} : D.Decision}
  {==}

def embedded(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +pay: D.Payment, +b: H.Budget, +fee: Word(256n), +msg: B.Bytes,
    +sizes: Read.widths(payer, account, value, pay), ok: payable(payer, value, pay, b, fee)) ->
    charged(net, payer, account, value, pay, b, fee, msg):
  match pay:
    case D.Sol{+to, +le}:
      ((p, (_, (v, (d, _)))), u) = sizes
      (+tip, (+rent, (+signer, (+lines, (keys, (valid, (paid, (fits, (render, shown))))))))) = ok
      native(net, payer, account, value, to, le, b, fee, msg, tip, rent, lines,
        N.admitted(net, payer, to, le, [], value, b, H.Fees{tip, rent, fee}, signer, lines, p, v, (d, Unit{}), (u, Unit{}),
          keys, header(to, b), {==}, count(b), valid, paid, fits, render, shown))
    case D.Spl{+src, +dst, +mint, +owner, +le, +n, +c}:
      ((p, (_, (v, (s, (d, (m, (o, _))))))), u) = sizes
      (+tip, (+rent, (paid, valid))) = ok
      raw = H.token_message(T.Checked{payer, src, dst, mint, owner, value, le, n}, c, b)
      token(net, payer, account, value, src, dst, mint, owner, le, n, c, b, fee, msg, tip, rent,
        S.prepared_token(net, payer, src, dst, mint, owner, value, le, n, c, b, H.Fees{tip, rent, fee}, p, s, d, m, o, paid, raw, {==}, v, u, valid))

def checked(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +fee: Word(256n), +msg: B.Bytes,
    valid: {D.valid(payer, account, value, p, b) == True{} : Bool}, same: {msg == D.message(payer, account, value, p, b) : B.Bytes},
    bill: charged(net, payer, account, value, p, b, fee, msg)) ->
    {D.check(net, payer, account, value, p, b, msg) == Done{D.Approved{payer, account, value, p, b, fee, msg}} : D.Decision}:
  +a : D.Approved = D.Approved{payer, account, value, p, b, fee, msg}
  %same : {D.confirm(Bool.and(M.same(msg, _), D.valid(payer, account, value, p, b)), net, payer, account, value, p, b, msg) == Done{a} : D.Decision}
  %Equal.sym(Bool, M.same(msg, msg), True{}, R.refl(msg)) :
    {D.confirm(Bool.and(_, D.valid(payer, account, value, p, b)), net, payer, account, value, p, b, msg) == Done{a} : D.Decision}
  %Equal.sym(Bool, D.valid(payer, account, value, p, b), True{}, valid) :
    {D.confirm(_, net, payer, account, value, p, b, msg) == Done{a} : D.Decision}
  bill

def restore(+net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, +fee: Word(256n), +msg: B.Bytes,
    read: Read.parsed(msg, p, b), accepted: {D.check(net, payer, account, value, p, b, msg) == Done{D.Approved{payer, account, value, p, b, fee, msg}} : D.Decision}) ->
    {D.decide(D.accounts(p), net, payer, account, value, msg) == Done{D.Approved{payer, account, value, p, b, fee, msg}} : D.Decision}:
  (marked, (budget, payment)) = read
  +a : D.Approved = D.Approved{payer, account, value, p, b, fee, msg}
  +xs = List.drop(&2, Nat, D.body(msg), 11n)
  %Equal.sym(Bool, D.marked(D.body(msg)), True{}, marked) :
    {Bool.pick(Unit -> D.Decision, _, _ => D.candidate(D.accounts(p), net, payer, account, value, msg, xs), _ => Fail{"Expected a leading nonce advance"})(Unit{}) == Done{a} : D.Decision}
  %Equal.sym(H.Budget, H.budget(xs), b, budget) :
    {D.check(net, payer, account, value, D.read(D.accounts(p), msg, D.skip(_, xs)), _, msg) == Done{a} : D.Decision}
  %Equal.sym(D.Payment, D.read(D.accounts(p), msg, D.skip(b, xs)), p, payment) :
    {D.check(net, payer, account, value, _, b, msg) == Done{a} : D.Decision}
  accepted

def complete(net, payer, account, value, payment, budget, fee, widths, valid, payable):
  +msg = D.message(payer, account, value, payment, budget)
  restore(net, payer, account, value, payment, budget, fee, msg, Read.recover(payer, account, value, payment, budget, widths),
    checked(net, payer, account, value, payment, budget, fee, msg, valid, {==},
      embedded(net, payer, account, value, payment, budget, fee, msg, widths, payable)))
