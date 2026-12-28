import Base
import ../spend/allow-proof.bend as A
import ../spend/allow.bend as Allow
import ../spend/decision.bend as G
import ../spend/decision-proof.bend as Decision
import ../spend/rules.bend as R
import ../amount-word-proof.bend as WordProof
import ../amount-word.bend as Amount
import bend-mathlib@0.8.0.0/nat.bend as N
import ./shape.bend as H
import ./build.bend as B
import ./policy.bend as P
import ./message.bend as M
import ./instruction-proof.bend as I
import ../spend/sum-proof.bend as L
import ../spend/decimal-proof.bend as D
import bend-kit-lemmas@0.1.5.1/lemmas.bend as W
import ../spend/facts.bend as F

# The second transfer to the same key must survive; sorting transfers instead of keys changes this list.
law prepared_native:
  for +net: String
  for +payer: B.Bytes
  for +rows: B.Rows
  for +block: B.Bytes
  for +b: H.Budget
  for +msg: B.Bytes
  for built: {P.prepare(net, payer, rows, block, b) == Done{msg} : P.Prepared}
  exs scope: String
  exs facts: F.Facts
  exs lines: List<&2, String>
  exs extra: P.Extra
  exs decoded: H.Budget
  {P.decide(P.Sol{}, net, msg, payer) == Done{P.Accepted{scope, facts, P.NativeLines{lines, rows, decoded}, extra}} : P.Decision} &
  {H.block(msg) == block : B.Bytes} & {H.instructions(decoded, 0n, []) == H.instructions(b, 0n, []) : B.Bytes}

def sum(rows: B.Rows) -> Nat:
  match rows:
    case Nil{}: 0n
    case M.Transfer{_, units} <> tail: Nat.add(Word.to_nat(64n, B.units(units)), sum(tail))

# Two valid u64 amounts can sum to 2^64; a wrapped zero must never reach the balance check.
law exact_total:
  for +rows: B.Rows
  for +net: String
  for +signer: String
  for +fee: Word(256n)
  for +owner: String
  for +rules: R.Rules
  for +context: G.Context
  D.exact(64n, B.total(rows), sum(rows)) & D.exact(256n, F.total(P.payments(rows)), sum(rows)) &
  {Decision.empty(G.check(G.Reasons, Some{G.Evidence{P.native(net, signer, rows, fee), owner, []}}, rules,
    errors => errors, _ => _ => _ => f => f(context))) ==
    Bool.and(A.specification(rules, P.native(net, signer, rows, fee)),
      Decision.amounts(F.total(P.payments(rows)), rules, net ++ ":native", fee, owner, context)) : Bool}

def same_add(+w: Word(64n), +rest: Maybe<&2, Word(64n)>) -> {L.plus(64n, w, rest) == B.add(w, rest) : Maybe<&2, Word(64n)>}:
  match rest:
    case None{}: {==}
    case Some{_}: {==}

def accumulate(+w: Word(64n), +rest: Maybe<&2, Word(64n)>, +n: Nat, +h: D.exact(64n, rest, n)) ->
    D.exact(64n, B.add(w, rest), Nat.add(Word.to_nat(64n, w), n)):
  %same_add(w, rest) : D.exact(64n, _, Nat.add(Word.to_nat(64n, w), n))
  L.accumulate(64n, w, rest, n, h)

def narrow(+rows: B.Rows) -> D.exact(64n, B.total(rows), sum(rows)):
  match rows:
    case Nil{}: W.word_zero_nat(64n)
    case M.Transfer{_, le} <> +tail:
      accumulate(B.units(le), B.total(tail), sum(tail), narrow(tail))

def wide(+rows: B.Rows) -> D.exact(256n, F.total(P.payments(rows)), sum(rows)):
  match rows:
    case Nil{}: W.word_zero_nat(256n)
    case M.Transfer{_, +le} <> +tail:
      +w = B.units(le)
      +value = Word.to_nat(64n, w)
      +amount = Amount.join(64n, 192n, w, Word.zero(192n))
      same = Equal.trans(Nat, L.value(amount), Nat.add(value, 0n), value, WordProof.join.scaled(64n, 192n, w, Word.zero(192n)), N.add_zero(value))
      %same : D.exact(256n, F.add(amount, F.total(P.payments(tail))), Nat.add(_, sum(tail)))
      L.add(amount, F.total(P.payments(tail)), sum(tail), wide(tail))

def exact_total(rows, net, signer, fee, owner, rules, context):
  +facts = P.native(net, signer, rows, fee)
  +e : Maybe<&2, G.Evidence> = Some{G.Evidence{facts, owner, []}}
  +amounts = Decision.amounts(F.total(P.payments(rows)), rules, net ++ ":native", fee, owner, context)
  (narrow(rows), (wide(rows), Equal.trans(Bool, Decision.empty(G.check(G.Reasons, e, rules, errors => errors, _ => _ => _ => f => f(context))),
    Decision.permitted(e, rules, context), Bool.and(A.specification(rules, facts), amounts), Decision.checks_exactly(e, rules, context),
    Equal.cong(Bool, Bool, a => Bool.and(a, amounts), Allow.allowed(rules, facts), A.specification(rules, facts), A.allowed_exactly(rules, facts)))))

def equal(+xs: B.Rows, +ys: B.Rows, +ok: {P.same_rows(xs, ys) == True{} : Bool}) -> {xs == ys : B.Rows}:
  match xs ys:
    case Nil{} Nil{}: {==}
    case Nil{} M.Transfer{k, v} <> t: I.false.elim({[] == M.Transfer{k, v} <> t : B.Rows}, ok)
    case M.Transfer{k, v} <> t Nil{}: I.false.elim({M.Transfer{k, v} <> t == [] : B.Rows}, ok)
    case M.Transfer{+x, +a} <> +t M.Transfer{+y, +b} <> +u:
      +rest = M.same(a, b) && P.same_rows(t, u)
      +h = I.and.right(M.same(x, y), rest, ok)
      %I.lists.equal(x, y, I.and.left(M.same(x, y), rest, ok)) : {M.Transfer{x, a} <> t == M.Transfer{_, b} <> u : B.Rows}
      %I.lists.equal(a, b, I.and.left(M.same(a, b), P.same_rows(t, u), h)) : {M.Transfer{x, a} <> t == M.Transfer{x, _} <> u : B.Rows}
      %equal(t, u, I.and.right(M.same(a, b), P.same_rows(t, u), h)) : {M.Transfer{x, a} <> t == M.Transfer{x, a} <> _ : B.Rows}
      {==}

def agreement(net: String, payer: B.Bytes, rows: B.Rows, block: B.Bytes, b: H.Budget, result: P.Prepared) -> Type:
  match result:
    case Fail{_}: Unit
    case Done{msg}:
      &scope: String -> &facts: F.Facts -> &lines: List<&2, String> -> &extra: P.Extra -> &decoded: H.Budget ->
      {P.decide(P.Sol{}, net, msg, payer) == Done{P.Accepted{scope, facts, P.NativeLines{lines, rows, decoded}, extra}} : P.Decision} &
      {H.block(msg) == block : B.Bytes} & {H.instructions(decoded, 0n, []) == H.instructions(b, 0n, []) : B.Bytes}

def checked(+valid: Bool, +net: String, +payer: B.Bytes, +rows: B.Rows, +block: B.Bytes, +b: H.Budget, +msg: B.Bytes,
    +scope: String, +facts: F.Facts, +lines: List<&2, String>, +actual: B.Rows, +decoded: H.Budget, +extra: P.Extra,
    e: {P.decide(P.Sol{}, net, msg, payer) == Done{P.Accepted{scope, facts, P.NativeLines{lines, actual, decoded}, extra}} : P.Decision},
    +h: {Bool.and(P.same_rows(actual, rows), Bool.and(M.same(H.block(msg), block), M.same(H.instructions(decoded, 0n, []), H.instructions(b, 0n, [])))) == valid : Bool}) ->
    agreement(net, payer, rows, block, b, M.checked(&2, B.Bytes, valid, "SOL message differs from requested payments", msg)):
  match valid:
    case False{}: Unit{}
    case True{}:
      +a = H.instructions(decoded, 0n, [])
      +z = H.instructions(b, 0n, [])
      +fields = M.same(H.block(msg), block) && M.same(a, z)
      +f = I.and.right(P.same_rows(actual, rows), fields, h)
      same = equal(actual, rows, I.and.left(P.same_rows(actual, rows), fields, h))
      (scope, (facts, (lines, (extra, (decoded, ((%same : {P.decide(P.Sol{}, net, msg, payer) == Done{P.Accepted{scope, facts, P.NativeLines{lines, _, decoded}, extra}} : P.Decision}; e),
        (I.lists.equal(H.block(msg), block, I.and.left(M.same(H.block(msg), block), M.same(a, z), f)),
         I.lists.equal(a, z, I.and.right(M.same(H.block(msg), block), M.same(a, z), f)))))))))

def confirm(+r: P.Decision, +net: String, +payer: B.Bytes, +rows: B.Rows, +block: B.Bytes, +b: H.Budget, +msg: B.Bytes,
    e: {P.decide(P.Sol{}, net, msg, payer) == r : P.Decision}) -> agreement(net, payer, rows, block, b, P.confirm(r, msg, rows, block, b)):
  match r:
    case Fail{_}: Unit{}
    case Done{P.Accepted{scope, facts, lines_review, extra}}:
      match lines_review:
        case P.NativeLines{lines, +actual, +decoded}:
          ok = P.same_rows(actual, rows) && (M.same(H.block(msg), block) && M.same(H.instructions(decoded, 0n, []), H.instructions(b, 0n, [])))
          checked(ok, net, payer, rows, block, b, msg, scope, facts, lines, actual, decoded, extra, e, {==})
        case P.TokenLines{_}: Unit{}

def sized(+ok: Bool, +net: String, +payer: B.Bytes, +rows: B.Rows, +block: B.Bytes, +b: H.Budget, +msg: B.Bytes) ->
    agreement(net, payer, rows, block, b, Result.bind(&2, &2, String, Unit, B.Bytes, M.checked(&2, Unit, ok, "Solana transaction exceeds 1232 bytes", Unit{}),
      _ => P.confirm(P.decide(P.Sol{}, net, msg, payer), msg, rows, block, b))):
  match ok:
    case False{}: Unit{}
    case True{}: confirm(P.decide(P.Sol{}, net, msg, payer), net, payer, rows, block, b, msg, {==})

def prepared_native(net, payer, rows, block, b, msg, built):
  +wire = H.native(False{}, b, payer, rows, block)
  %built : agreement(net, payer, rows, block, b, _)
  sized(Nat.is_le(List.length(&2, Nat, wire), 1167n), net, payer, rows, block, b, wire)
