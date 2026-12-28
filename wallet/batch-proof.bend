import Base
import ./batch.bend as B
import ./account.bend as Account
import ./ledger.bend as Ledger
import ../spend/rules.bend as Rules
import ./payment.bend as P
import ./payment-proof.bend as Budget
import ./units-proof.bend as Units
import bend-mathlib@0.8.0.0/bool.bend as Logic
import ../bitcoin/address.bend as Addr
import bend-mathlib@0.8.0.0/nat.bend as N
import ./funding.bend as F
import ./funding-proof.bend as Export
import ../address-proof.bend as Eq
import ./psbt.bend as PS
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as I
import ../btc/balance-proof.bend as Balance
import ../amount-proof.bend as D
import ../amount-display-proof.bend as Display
import ../amount-word.bend as W
import ../amount.bend as A
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/string.bend as S

# Truncating 1.000000001 to eight places would lose part of the payment.
law decimal_exact:
  for +whole: String
  for +fraction: String
  for +v: Tx.Sats
  for +parsed: {B.decimal(whole, fraction) == Some{v} : Maybe<&2, Tx.Sats>}
  {Nat.is_le(String.length(fraction), 8n) == True{} : Bool} &
  {Units.multiply(Nat.sub(8n, String.length(fraction)), D.value(whole ++ fraction)) == Some{Int.U64.to_nat(I.amount(v))} : Maybe<&2, Nat>}

def evidence(result: B.Amount, raw: String) -> Type:
  match result:
    case None{}: Unit
    case Some{v}: {D.value(raw) == Some{Int.U64.to_nat(I.amount(v))} : Maybe<&2, Nat>}

def value(+ok: Bool, +raw: String, +v: Tx.Sats, eq: {String.eq(A.trim(raw), W.show(I.amount(v))) == ok : Bool}) ->
  evidence(B.exact(ok, v), raw):
  match ok:
    case False{}: Unit{}
    case True{}:
      +a = I.amount(v)
      %D.trim.value(raw) : {_ == Some{Int.U64.to_nat(a)} : Maybe<&2, Nat>}
      Equal.trans(Maybe<&2, Nat>, D.value(A.trim(raw)), D.value(W.show(a)), Some{Int.U64.to_nat(a)},
        Equal.cong(String, Maybe<&2, Nat>, s => D.value(s), A.trim(raw), W.show(a), S.eq_of_eq_true(A.trim(raw), W.show(a), eq)), Display.show(a))

def verified(+raw: String, +m: B.Amount) -> evidence(B.verify(raw, m), raw):
  match m:
    case None{}: Unit{}
    case Some{+v}: value(String.eq(A.trim(raw), W.show(I.amount(v))), raw, v, {==})

def precision(result: B.Amount, fits: Bool) -> Type:
  match result:
    case None{}: Unit
    case Some{_}: {fits == True{} : Bool}

def accepted(+m: B.Amount) -> precision(m, True{}):
  match m:
    case None{}: Unit{}
    case Some{_}: {==}

def guarded(+fits: Bool, +before: Bool, +after: Bool, +ok: Bool, +value: Maybe<&2, Int.U64>, +raw: String) ->
  precision(B.verify(raw, B.halves(ok, Bool.pick(Maybe<&2, Int.U64>, (before && fits) && after, value, None{}))), fits):
  match fits before ok:
    case True{} _ _:
      accepted(B.verify(raw, B.halves(ok, Bool.pick(Maybe<&2, Int.U64>, (before && True{}) && after, value, None{}))))
    case False{} False{} False{}: Unit{}
    case False{} True{} False{}: Unit{}
    case False{} False{} True{}: Unit{}
    case False{} True{} True{}: Unit{}

def bounded(+w: String, +f: String) -> precision(B.decimal(w, f), Nat.is_le(String.length(f), 8n)):
  +raw = w ++ String.take(f ++ "00000000", 8n)
  guarded(Nat.is_le(String.length(f), 8n), Nat.is_lt(0n, String.length(w)) && Nat.is_le(String.length(w), 8n),
    Nat.is_lt(0n, String.length(f)), Rules.decimal_text(w) && Rules.all(Char.is_digit, f), P.bounded(A.trim(raw), Int.U64.read(raw)), raw)

def suffix(+f: String, +n: Nat, fits: {Nat.is_le(String.length(f), n) == True{} : Bool}) ->
  {String.take(f ++ "00000000", n) == f ++ String.take("00000000", Nat.sub(n, String.length(f))) : String}:
  match f n:
    case SNil{} 0n: {==}
    case SNil{} 1n+_: {==}
    case SCon{_, _} 0n: Empty.absurd({String.take(f ++ "00000000", 0n) == f ++ String.take("00000000", Nat.sub(0n, String.length(f))) : String}, Logic.false_ne_true()(fits))
    case SCon{+c, +tail} 1n+ +k:
      Equal.cong(String, String, s => SCon{c, s}, String.take(tail ++ "00000000", k),
        tail ++ String.take("00000000", Nat.sub(k, String.length(tail))), suffix(tail, k, fits))

def zeros(+length: Nat) ->
  {String.take("00000000", Nat.sub(8n, length)) == String.repeat("0", Nat.sub(8n, length)) : String}:
  match length:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n+_: {==}

def scaled(+w: String, +f: String, fits: {Nat.is_le(String.length(f), 8n) == True{} : Bool}) ->
  {D.value(w ++ String.take(f ++ "00000000", 8n)) == Units.multiply(Nat.sub(8n, String.length(f)), D.value(w ++ f)) : Maybe<&2, Nat>}:
  +k = Nat.sub(8n, String.length(f))
  +want = Units.multiply(k, D.value(w ++ f))
  %Equal.sym(String, String.take(f ++ "00000000", 8n), f ++ String.take("00000000", k), suffix(f, 8n, fits)) : {D.value(w ++ _) == want : Maybe<&2, Nat>}
  %Equal.sym(String, String.take("00000000", k), String.repeat("0", k), zeros(String.length(f))) : {D.value(w ++ (f ++ _)) == want : Maybe<&2, Nat>}
  %S.append_assoc(w, f, String.repeat("0", k)) : {D.value(_) == want : Maybe<&2, Nat>}
  Units.pad(w ++ f, k, [])

def decimal_exact(whole, fraction, v, parsed):
  +raw = whole ++ String.take(fraction ++ "00000000", 8n)
  +fits : {Nat.is_le(String.length(fraction), 8n) == True{} : Bool} = (
    %parsed : precision(_, Nat.is_le(String.length(fraction), 8n))
    bounded(whole, fraction)
  )
  (fits, (%scaled(whole, fraction, fits) : {_ == Some{Int.U64.to_nat(I.amount(v))} : Maybe<&2, Nat>}
    %parsed : evidence(_, raw)
    verified(raw, B.halves(Rules.decimal_text(whole) && Rules.all(Char.is_digit, fraction), P.decimal(whole, fraction)))))

def Request() -> Data: Maybe<&2, Balance.Outs>

def projected(result: B.Parsed) -> Request:
  match result:
    case Fail{_}: None{}
    case Done{rows}: Some{B.outputs(rows)}

def Output() -> Data: Maybe<&2, Tx.TxOut>

def output(account: Maybe<&2, Account.Account>, amount: B.Amount) -> Output:
  match account amount:
    case Some{Account.Account{_, _, _, _, script}} Some{v}: Some{Tx.TxOut{P.halves(I.amount(v)), script}}
    case _ _: None{}

def wanted(xs: B.Lines, net: String) -> Output:
  match xs:
    case [a, text, _]: output(Account.inspect("btc", net, a), B.amount(String.split(text, '.')))
    case _: None{}

def source(result: B.Checked, want: Output) -> Type:
  match result:
    case Fail{_}: Unit
    case Done{B.Next{B.Row{_, _, _, v, script}, _}}: {Some{Tx.TxOut{P.halves(v), script}} == want : Output}

def retain(+dust: Bool, +duplicate: Maybe<&2, Nat>, +total: Maybe<&2, Int.U64>, +n: Nat, +a: String, +label: String, +v: Int.U64, +script: B.Bytes) ->
  source(B.checked(dust, duplicate, total, B.Row{n, a, label, v, script}, "total exceeds Bitcoin supply"), Some{Tx.TxOut{P.halves(v), script}}):
  match dust duplicate total:
    case False{} None{} None{}: Unit{}
    case False{} None{} Some{_}: Unit{}
    case False{} Some{_} None{}: Unit{}
    case False{} Some{_} Some{_}: Unit{}
    case True{} Some{_} None{}: Unit{}
    case True{} Some{_} Some{_}: Unit{}
    case True{} None{} None{}: Unit{}
    case True{} None{} Some{_}: {==}

def recipient(+account: Maybe<&2, Account.Account>, +amount: B.Amount, +label: String, +n: Nat, +seen: B.Rows, +sum: Int.U64) ->
  source(B.recipient(account, amount, label, n, seen, sum), output(account, amount)):
  match account amount:
    case None{} None{}: Unit{}
    case None{} Some{_}: Unit{}
    case Some{Account.Account{_, _, _, _, _}} None{}: Unit{}
    case Some{Account.Account{_, _, +a, kind, script}} Some{+v}:
      +sats = I.amount(v)
      retain(Int.U64.is_le(P.dust(String.eq(kind, "P2TR")), sats), B.duplicate(seen, a, sats, label), Ledger.add(sum, sats), n, a, label, sats, script)

def selected(+ok: Bool, +check: B.Checked, +message: String, +want: Output, h: source(check, want)) ->
  source(Bool.pick(Unit -> B.Checked, ok, _ => check, _ => Fail{message})(Unit{}), want):
  match ok:
    case True{}: h
    case False{}: Unit{}

def fields(+xs: B.Lines, +net: String, +n: Nat, +seen: B.Rows, +sum: Int.U64) ->
  source(B.fields(xs, B.Bitcoin{}, net, n, seen, sum), wanted(xs, net)):
  match xs:
    case [a, text, +label]:
      +account = Account.inspect("btc", net, a)
      +amount = B.amount(String.split(text, '.'))
      selected(Nat.is_le(String.length(label), 64n) && Rules.all(B.printable, label), B.recipient(account, amount, label, n, seen, sum),
        "invalid reference", output(account, amount), recipient(account, amount, label, n, seen, sum))
    case []: Unit{}
    case [_]: Unit{}
    case [_, _]: Unit{}
    case _ <> _ <> _ <> _ <> _: Unit{}

def sourced(+line: String, +net: String, +n: Nat, +seen: B.Rows, +sum: Int.U64) ->
  source(B.check(line, B.Bitcoin{}, net, n, seen, sum), wanted(String.split(line, ','), net)):
  +xs = String.split(line, ',')
  selected(Nat.is_le(n, 129n) && Nat.is_le(String.length(line), 173n), B.fields(xs, B.Bitcoin{}, net, n, seen, sum),
    "row or batch too long", wanted(xs, net), fields(xs, net, n, seen, sum))

def require_row(result: B.Checked, want: Output, next: B.Row -> Int.U64 -> Request) -> Request:
  match result:
    case Fail{_}: None{}
    case Done{B.Next{row, total}}: P.cons(want, next(row, total))

def expected(xs: B.Lines, +net: String, +n: Nat, +seen: B.Rows, sum: Int.U64) -> Request:
  match xs:
    case Nil{}: Some{[]}
    case +line <> rest:
      require_row(B.check(line, B.Bitcoin{}, net, n, seen, sum), wanted(String.split(line, ','), net), row => total => expected(rest, net, 1n+n, row <> seen, total))

def valid(xs: Maybe<&2, B.Lines>, net: String) -> Request:
  match xs:
    case Some{line <> tail}: expected(line <> tail, net, 2n, [], Int.U64.from_u32(0))
    case _: None{}

# A valid prefix followed by dust or an ambiguous duplicate is not a payment.
law all_rows:
  for +text: String
  for +network: String
  {projected(B.parse(text, B.Bitcoin{}, network)) == valid(B.lines(text), network) : Request}

def cons(+n: Nat, +a: String, +label: String, +v: Int.U64, +script: B.Bytes, +r: B.Parsed) ->
  {projected(B.cons(B.Row{n, a, label, v, script}, r)) == P.cons(Some{Tx.TxOut{P.halves(v), script}}, projected(r)) : Request}:
  match r:
    case Done{_}: {==}
    case Fail{_}: {==}

def step(+check: B.Checked, +want: Output, from_line: source(check, want), +net: String, +n: Nat, +seen: B.Rows, +tail: B.Lines,
  ih: @+row: B.Row -> @+sum: Int.U64 -> {projected(B.scan(tail, B.Bitcoin{}, net, 1n+n, row <> seen, sum)) == expected(tail, net, 1n+n, row <> seen, sum) : Request}) ->
  {projected(B.step(check, n, row => sum => B.scan(tail, B.Bitcoin{}, net, 1n+n, row <> seen, sum))) ==
    require_row(check, want, row => sum => expected(tail, net, 1n+n, row <> seen, sum)) : Request}:
  match check:
    case Fail{_}: {==}
    case Done{B.Next{B.Row{+i, +a, +label, +v, +script}, +sum}}:
      +row : B.Row = B.Row{i, a, label, v, script}
      +r = B.scan(tail, B.Bitcoin{}, net, 1n+n, row <> seen, sum)
      %from_line : {projected(B.cons(row, r)) == P.cons(_, expected(tail, net, 1n+n, row <> seen, sum)) : Request}
      %ih(row, sum) : {projected(B.cons(row, r)) == P.cons(Some{Tx.TxOut{P.halves(v), script}}, _) : Request}
      cons(i, a, label, v, script, r)

def scan(+xs: B.Lines, +net: String, +n: Nat, +seen: B.Rows, +sum: Int.U64) ->
  {projected(B.scan(xs, B.Bitcoin{}, net, n, seen, sum)) == expected(xs, net, n, seen, sum) : Request}:
  match xs:
    case Nil{}: {==}
    case +line <> +tail:
      step(B.check(line, B.Bitcoin{}, net, n, seen, sum), wanted(String.split(line, ','), net), sourced(line, net, n, seen, sum),
        net, n, seen, tail, +row => +total => scan(tail, net, 1n+n, row <> seen, total))

def start(+xs: Maybe<&2, B.Lines>, +net: String) -> {projected(B.start(xs, B.Bitcoin{}, net)) == valid(xs, net) : Request}:
  match xs:
    case None{}: {==}
    case Some{Nil{}}: {==}
    case Some{line <> rest}: scan(line <> rest, net, 2n, [], Int.U64.from_u32(0))

def all_rows(text, network): start(B.lines(text), network)

def carries(result: Maybe<&2, P.Payment>, +outs: Balance.Outs, +limit: String, +funds: List<&2, PS.Funding>, +change: PS.Change, +fee: Tx.Sats) -> Type:
  match result:
    case None{}: Unit
    case Some{P.Payment{+os, +total, _, +cap}}:
      {os == outs : Balance.Outs} & {P.sats(limit) == Some{cap} : Maybe<&2, Int.U64>} &
      {Int.U64.to_nat(total) == Balance.total(outs) : Nat} &
      Export.guarantee(funds, outs, change, fee, cap, F.export(funds, os, change, fee, cap))

def picked(+ok: Bool, +outs: Balance.Outs, +limit: String, +funds: List<&2, PS.Funding>, +change: PS.Change, +fee: Tx.Sats, +total: Int.U64, +rate: Nat, +cap: Int.U64,
    bound: {P.sats(limit) == Some{cap} : Maybe<&2, Int.U64>}, sum: {Int.U64.to_nat(total) == Balance.total(outs) : Nat}) ->
  carries(Bool.pick(Maybe<&2, P.Payment>, ok, Some{P.Payment{outs, total, rate, cap}}, None{}), outs, limit, funds, change, fee):
  match ok:
    case False{}: Unit{}
    case True{}: ({==}, (bound, (sum, Export.funded_export(funds, outs, change, fee, cap))))

def finished(+a: Maybe<&2, Int.U64>, +b: Maybe<&2, Int.U64>, +outs: Balance.Outs, +limit: String, +funds: List<&2, PS.Funding>, +change: PS.Change, +fee: Tx.Sats, +rate: Nat, +units: Nat,
    bound: {P.sats(limit) == b : Maybe<&2, Int.U64>}, sum: Balance.exact(a, Balance.total(outs))) ->
  carries(P.finish(a, b, rate, outs, units), outs, limit, funds, change, fee):
  match a b:
    case None{} _: Unit{}
    case Some{_} None{}: Unit{}
    case Some{+total} Some{+cap}: picked(P.within(total, cap, rate, units), outs, limit, funds, change, fee, total, rate, cap, bound, sum)

def built(+outs: Balance.Outs, +limit: String, +funds: List<&2, PS.Funding>, +change: PS.Change, +fee: Tx.Sats, +rate: Nat) ->
  carries(P.build(Some{outs}, Some{rate}, limit, 0n, 1n), outs, limit, funds, change, fee):
  match outs:
    case Nil{}: Unit{}
    case +h <> +t:
      +os : Balance.Outs = h <> t
      finished(I.total(os), P.sats(limit), os, limit, funds, change, fee, rate, P.weight(0n, 1n, os), {==}, Balance.summed(os))

def allowed(+outs: Balance.Outs, +rate: Nat, limit: String) -> Bool:
  match outs:
    case Nil{}: False{}
    case +h <> +t:
      +os : Balance.Outs = h <> t
      Budget.allowed(I.total(os), P.sats(limit), rate, P.weight(0n, 1n, os))

def admission(+outs: Balance.Outs, +rate: Nat, +limit: String) ->
  {Budget.accepts(P.build(Some{outs}, Some{rate}, limit, 0n, 1n)) == allowed(outs, rate, limit) : Bool}:
  match outs:
    case Nil{}: {==}
    case h <> t: Budget.accepts_exact(h, t, limit, rate, 0n, 1n)

def reflexive(+bs: B.Bytes) -> {Addr.same(bs, bs) == True{} : Bool}:
  match bs:
    case Nil{}: {==}
    case +b <> +tail:
      %N.is_eq_refl_sym(b) : {Bool.and(_, Addr.same(tail, tail)) == True{} : Bool}
      reflexive(tail)

def equal(+a: B.Bytes, +b: B.Bytes, h: {a == b : B.Bytes}) -> {Addr.same(a, b) == True{} : Bool}:
  %h : {Addr.same(a, _) == True{} : Bool}
  reflexive(a)

def reviewed(+rows: B.Rows, +tx: Tx.Tx, +extra: B.Bytes) -> Type:
  +actual = Tx.outs(I.outputs(I.Plan{tx, []}))
  +want = Tx.cat(Tx.outs(B.outputs(rows)), extra)
  ({B.matches(rows, extra, tx) == True{} : Bool} -> {actual == want : B.Bytes}) &
  ({actual == want : B.Bytes} -> {B.matches(rows, extra, tx) == True{} : Bool})

def checked(+rows: B.Rows, +tx: Tx.Tx, +extra: B.Bytes) -> reviewed(rows, tx, extra):
  match tx:
    case Tx.Tx{_, _, +os, _}:
      +want = Tx.cat(Tx.outs(B.outputs(rows)), extra)
      (h => Eq.same.exact(Tx.outs(os), want, h), h => equal(Tx.outs(os), want, h))

# Two equal outputs with different labels must survive twice, even before identical change.
law rows_exported:
  for +text: String
  for +network: String
  for +rows: B.Rows
  for +funds: List<&2, PS.Funding>
  for +change: PS.Change
  for +fee: Tx.Sats
  for +rate: Nat
  for +limit: String
  for +tx: Tx.Tx
  for +extra: B.Bytes
  for parsed: {B.parse(text, B.Bitcoin{}, network) == Done{rows} : B.Parsed}
  {valid(B.lines(text), network) == Some{B.outputs(rows)} : Request} & reviewed(rows, tx, extra) &
  {Budget.accepts(P.build(Some{B.outputs(rows)}, Some{rate}, limit, 0n, 1n)) == allowed(B.outputs(rows), rate, limit) : Bool} &
  carries(P.build(Some{B.outputs(rows)}, Some{rate}, limit, 0n, 1n), B.outputs(rows), limit, funds, change, fee)

def rows_exported(text, network, rows, funds, change, fee, rate, limit, tx, extra, parsed):
  +outs = B.outputs(rows)
  eq = Equal.trans(Request, valid(B.lines(text), network), projected(B.parse(text, B.Bitcoin{}, network)), Some{outs},
    Equal.sym(Request, projected(B.parse(text, B.Bitcoin{}, network)), valid(B.lines(text), network), all_rows(text, network)),
    Equal.cong(B.Parsed, Request, r => projected(r), B.parse(text, B.Bitcoin{}, network), Done{rows}, parsed))
  (eq, (checked(rows, tx, extra), (admission(outs, rate, limit), built(outs, limit, funds, change, fee, rate))))
