import Base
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
import ../spend/quote.bend as Quote
import ../spend/quote-proof.bend as Q
import ../spend/ledger-proof.bend as L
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

law native_instructions:
  for +msg: B.Bytes
  for +payer: B.Bytes
  for +network: String
  for +rows: List<&2, M.Transfer>
  for parsed: {M.parse(msg, payer) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  S.message(msg, payer, rows) &
  (&xs: List<&2, F.Payment> ->
    {P.native(network, M.address(payer), rows, P.fee()) == F.Facts{network, M.address(payer), R.Transfer{}, network ++ ":native", xs, Int.Int.bits(256n, 5000n)} : F.Facts} & covers(rows, xs))

def native_instructions(msg, payer, network, rows, parsed):
  (%parsed : S.holds(rs => S.message(msg, payer, rs), _)
   Request.parse.exact(msg, payer), (P.payments(rows), ({==}, all_rows(rows))))

law checked_instruction:
  for +msg: B.Bytes
  for +network: String
  for +payer: B.Bytes
  for +source: B.Bytes
  for +destination: B.Bytes
  for +mint: B.Bytes
  for +owner: B.Bytes
  for +block: B.Bytes
  for +units: B.Bytes
  for +decimals: Nat
  for valid: {T.valid(msg, T.Checked{payer, source, destination, mint, owner, block, units, decimals}) == True{} : Bool}
  {msg == T.message(T.Checked{payer, source, destination, mint, owner, block, units, decimals}) : B.Bytes} &
  {P.spl(network, M.address(payer), T.Checked{payer, source, destination, mint, owner, block, units, decimals}, P.fee()) ==
    F.Facts{network, M.address(payer), R.Transfer{}, network ++ (":spl:" ++ M.address(mint)), [expected(owner, units)], Int.Int.bits(256n, 5000n)} : F.Facts}

def checked_instruction(msg, network, payer, source, destination, mint, owner, block, units, decimals, valid):
  (I.lists.equal(msg, T.message(T.Checked{payer, source, destination, mint, owner, block, units, decimals}), valid), {==})

# Q.result gives the exact ceiling on success and the overflow test on refusal.
law priority_exact:
  for +limit: Word(256n)
  for +price: Word(256n)
  for +result: Maybe<&2, Word(256n)>
  for got: {Quote.convert(256n, limit, price, Int.Int.bits(256n, 1000000n)) == result : Maybe<&2, Word(256n)>}
  Q.result(256n, Nat.mul(Word.to_nat(256n, limit), Word.to_nat(256n, price)), Word.to_nat(256n, Int.Int.bits(256n, 1000000n)), result)

def priority_exact(limit, price, result, got):
  %got : Q.result(256n, Nat.mul(Word.to_nat(256n, limit), Word.to_nat(256n, price)), Word.to_nat(256n, Int.Int.bits(256n, 1000000n)), _)
  Q.conversion(256n, limit, price, Int.Int.bits(256n, 1000000n))

def tip_spec(b: P.Budget, result: Maybe<&2, Word(256n)>) -> Type:
  match b:
    case P.Default{}: {Some{Word.zero(256n)} == result : Maybe<&2, Word(256n)>}
    case P.Limit{_}: {Some{Word.zero(256n)} == result : Maybe<&2, Word(256n)>}
    case P.Priced{limit, price}:
      {Quote.convert(256n, Amount.join(32n, 224n, limit, Word.zero(224n)), Amount.join(64n, 192n, price, Word.zero(192n)),
        Int.Int.bits(256n, 1000000n)) == result : Maybe<&2, Word(256n)>}

def charged(+b: P.Budget, +result: Maybe<&2, Word(256n)>, got: {P.surcharge(b) == result : Maybe<&2, Word(256n)>}) -> tip_spec(b, result):
  match b:
    case P.Default{}: got
    case P.Limit{_}: got
    case P.Priced{_, _}: got

def creation_count(c: P.Creation) -> Nat:
  match c:
    case P.Existing{}: 0n
    case P.Create{}: 1n
    case P.Idempotent{}: 1n

def account_cost(+c: P.Creation) -> {P.creates(c) == Nat.is_eq(creation_count(c), 1n) : Bool}:
  match c:
    case P.Existing{}: {==}
    case P.Create{}: {==}
    case P.Idempotent{}: {==}

def summed(+base: Word(256n), +rent: Word(256n), +tip: Word(256n), +total: Word(256n),
  got: {F.add(base, F.add(rent, Some{tip})) == Some{total} : Maybe<&2, Word(256n)>}) ->
  {L.value(total) == Nat.add(L.value(base), Nat.add(L.value(rent), L.value(tip))) : Nat}:
  %got : Decimal.exact(256n, _, Nat.add(L.value(base), Nat.add(L.value(rent), L.value(tip))))
  L.add(base, F.add(rent, Some{tip}), Nat.add(L.value(rent), L.value(tip)), L.add(rent, Some{tip}, L.value(tip), {==}))

def charge(b: P.Budget, create: Bool, total: Word(256n)) -> Type:
  &tip: Word(256n) -> tip_spec(b, Some{tip}) &
    {L.value(total) == Nat.add(L.value(P.fee()), Nat.add(L.value(P.rent(create)), L.value(tip))) : Nat}

law budget_instructions:
  for +msg: B.Bytes
  for +payer: B.Bytes
  for +network: String
  for +v0: Bool
  for +ro: Nat
  for +n: Nat
  for +data: B.Bytes
  for +i: Nat
  for +b: P.Budget
  for +k: Nat
  for +tail: B.Bytes
  for +rows: List<&2, M.Transfer>
  for +tip: Word(256n)
  for +total: Word(256n)
  for program: {P.program(ro, n, data, i) == True{} : Bool}
  for valid: {M.same(msg, P.extended(P.Layout{v0, ro, n, data, i, b, k, tail})) == True{} : Bool}
  for parsed: {M.parse(P.plain(P.Layout{v0, ro, n, data, i, b, k, tail}), payer) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  for priced: {P.surcharge(b) == Some{tip} : Maybe<&2, Word(256n)>}
  for cost: {F.add(P.fee(), F.add(P.rent(False{}), Some{tip})) == Some{total} : Maybe<&2, Word(256n)>}
  {msg == P.prefix(v0, 1n <> 0n <> ro <> n <> List.append(&2, Nat, data, Nat.add(P.count(b), k) <> P.instructions(b, i, tail))) : B.Bytes} &
  S.message(P.prefix(v0, 1n <> 0n <> ro <> n <> List.append(&2, Nat, data, k <> tail)), payer, rows) &
  (&xs: List<&2, F.Payment> ->
    {P.native(network, M.address(payer), rows, total) == F.Facts{network, M.address(payer), R.Transfer{}, network ++ ":native", xs, total} : F.Facts} & covers(rows, xs)) &
  charge(b, False{}, total)

def budget_instructions(msg, payer, network, v0, ro, n, data, i, b, k, tail, rows, tip, total, program, valid, parsed, priced, cost):
  +x : P.Native = P.Layout{v0, ro, n, data, i, b, k, tail}
  (I.lists.equal(msg, P.extended(x), valid),
    ((%parsed : S.holds(rs => S.message(P.plain(x), payer, rs), _)
      Request.parse.exact(P.plain(x), payer)),
     ((P.payments(rows), ({==}, all_rows(rows))), (tip, (charged(b, Some{tip}, priced), summed(P.fee(), P.rent(False{}), tip, total, cost))))))

law token_instructions:
  for +msg: B.Bytes
  for +network: String
  for +payer: B.Bytes
  for +source: B.Bytes
  for +destination: B.Bytes
  for +mint: B.Bytes
  for +owner: B.Bytes
  for +block: B.Bytes
  for +units: B.Bytes
  for +decimals: Nat
  for +c: P.Creation
  for +b: P.Budget
  for +tip: Word(256n)
  for +total: Word(256n)
  for valid: {M.same(msg, P.token_message(T.Checked{payer, source, destination, mint, owner, block, units, decimals}, c, b)) == True{} : Bool}
  for priced: {P.surcharge(b) == Some{tip} : Maybe<&2, Word(256n)>}
  for cost: {F.add(P.fee(), F.add(P.rent(P.creates(c)), Some{tip})) == Some{total} : Maybe<&2, Word(256n)>}
  {msg == P.token_message(T.Checked{payer, source, destination, mint, owner, block, units, decimals}, c, b) : B.Bytes} &
  {P.spl(network, M.address(payer), T.Checked{payer, source, destination, mint, owner, block, units, decimals}, total) ==
    F.Facts{network, M.address(payer), R.Transfer{}, network ++ (":spl:" ++ M.address(mint)), [expected(owner, units)], total} : F.Facts} &
  {P.creates(c) == Nat.is_eq(creation_count(c), 1n) : Bool} & charge(b, P.creates(c), total)

def token_instructions(msg, network, payer, source, destination, mint, owner, block, units, decimals, c, b, tip, total, valid, priced, cost):
  (I.lists.equal(msg, P.token_message(T.Checked{payer, source, destination, mint, owner, block, units, decimals}, c, b), valid),
   ({==}, (account_cost(c), (tip, (charged(b, Some{tip}, priced), summed(P.fee(), P.rent(P.creates(c)), tip, total, cost))))))
