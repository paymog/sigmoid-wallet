import Base
import ./intent.bend as I
import ./wire.bend as W
import ./review-field.bend as F
import ../decoding.bend as D
import ./PROOF.bend as L
import ../wallet/evm-auth-proof.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import ./review-field-proof.bend as H
import ./encode.bend as E
import ../amount.bend as Amount
import ../spend/decision.bend as Gate
import ../spend/decision-proof.bend as Decision
import ../spend/rules.bend as R
import ./envelope.bend as C
import ../spend/facts.bend as Facts
import ../spend/allow.bend as Allow
import ../spend/sum-proof.bend as Sum
import ./grant-proof.bend as G

def number(+x: I.Octets, n: Nat) -> Bool:
  Nat.is_le(List.length(&2, Nat, x), n) && (F.sized(F.pad(x), 32n) && I.equal_bytes(W.trim_zero(F.pad(x)), x))

def contract(+x: I.Octets) -> Bool:
  F.sized(x, 20n) && (Bool.not(I.equal_bytes(x, List.replicate(Nat, 20n, 0n))) && F.decoded(x, D.hex(D.hex_encode(x))))

def split(+x: I.Octets, +y: I.Octets) -> {C.split(C.join(x, y), List.length(&2, Nat, x)) == I.Field{x, y} : I.Field}:
  +n = List.length(&2, Nat, x)
  +xs = C.join(x, y)
  %L.take_append(x, y) : {C.split(xs, n) == I.Field{_, y} : I.Field}
  %L.drop_append(x, y) : {C.split(xs, n) == I.Field{List.take(&2, Nat, xs, n), _} : I.Field}
  {==}

def large(+x: I.Octets, +y: I.Octets) -> {C.scalar((128n+List.length(&2, Nat, x)) <> C.join(x, y)) == I.Field{x, y} : I.Field}:
  match x:
    case Nil{}: split([], y)
    case h <> t: split(h <> t, y)

def single(+small: Bool, +x: Nat, +y: I.Octets, h: {Nat.is_lt(x, 128n) == small : Bool}) ->
    {C.scalar(C.join(Bool.pick(I.Octets, small, [x], [129n, x]), y)) == I.Field{[x], y} : I.Field}:
  match small:
    case False{}: large([x], y)
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(x, 128n), True{}, h) : {C.tagged(_, x, y) == I.Field{[x], y} : I.Field}
      {==}

def scalar(+x: I.Octets, +y: I.Octets) -> {C.scalar(E.int_then(x, y)) == I.Field{x, y} : I.Field}:
  match x:
    case Nil{}: large([], y)
    case h <> Nil{}: single(Nat.is_lt(h, 128n), h, y, {==})
    case h <> k <> rest: large(x, y)

def assoc(+a: I.Octets, +b: I.Octets, +c: I.Octets) -> {C.join(C.join(a, b), c) == C.join(a, C.join(b, c)) : I.Octets}:
  match a:
    case Nil{}: {==}
    case h <> t:
      %assoc(t, b, c) : {C.join(C.join(a, b), c) == (h <> _) : I.Octets}
      {==}

def width(+x: I.Octets, +n: Nat, ok: H.yes(F.sized(x, n))) -> {List.length(&2, Nat, x) == n : Nat}:
  +m = List.length(&2, Nat, x)
  N.eq_of_is_eq(m, n, B.eq_true_of_and_right(F.digits(x), Nat.is_eq(m, n), ok))

def word(+x: I.Octets, +y: I.Octets, +n: Nat, ok: H.yes(F.sized(x, n))) ->
    {C.split(C.join(C.join(x, y), [192n]), n) == I.Field{x, C.join(y, [192n])} : I.Field}:
  %width(x, n, ok) : {C.split(C.join(C.join(x, y), [192n]), _) == I.Field{x, C.join(y, [192n])} : I.Field}
  %Equal.sym(I.Octets, C.join(C.join(x, y), [192n]), C.join(x, C.join(y, [192n])), assoc(x, y, [192n])) :
    {C.split(_, List.length(&2, Nat, x)) == I.Field{x, C.join(y, [192n])} : I.Field}
  split(x, C.join(y, [192n]))

def read_scalar(+r: I.Field, +prev: I.Octets, +x: I.Octets, +rest: I.Octets,
    h: {r == I.Field{prev, E.int_then(x, rest)} : I.Field}) -> {C.scalar(I.rest(r)) == I.Field{x, rest} : I.Field}:
  %Equal.sym(I.Field, r, I.Field{prev, E.int_then(x, rest)}, h) : {C.scalar(I.rest(_)) == I.Field{x, rest} : I.Field}
  scalar(x, rest)

def read_word(+r: I.Field, +prev: I.Octets, +tail: I.Octets, +skip: Nat, +x: I.Octets, +rest: I.Octets, +n: Nat,
    h: {r == I.Field{prev, tail} : I.Field}, start: {List.drop(&2, Nat, tail, skip) == C.join(C.join(x, rest), [192n]) : I.Octets},
    ok: H.yes(F.sized(x, n))) -> {C.split(List.drop(&2, Nat, I.rest(r), skip), n) == I.Field{x, C.join(rest, [192n])} : I.Field}:
  %Equal.sym(I.Field, r, I.Field{prev, tail}, h) : {C.split(List.drop(&2, Nat, I.rest(_), skip), n) == I.Field{x, C.join(rest, [192n])} : I.Field}
  %Equal.sym(I.Octets, List.drop(&2, Nat, tail, skip), C.join(C.join(x, rest), [192n]), start) : {C.split(_, n) == I.Field{x, C.join(rest, [192n])} : I.Field}
  word(x, rest, n, ok)

def next(+r: I.Field, +prev: I.Octets, +x: I.Octets, +rest: I.Octets,
    h: {r == I.Field{prev, C.join(C.join(x, rest), [192n])} : I.Field}, ok: H.yes(F.sized(x, 32n))) ->
    {C.split(I.rest(r), 32n) == I.Field{x, C.join(rest, [192n])} : I.Field}:
  %Equal.sym(I.Field, r, I.Field{prev, C.join(C.join(x, rest), [192n])}, h) : {C.split(I.rest(_), 32n) == I.Field{x, C.join(rest, [192n])} : I.Field}
  word(x, rest, 32n, ok)

def found(+r: I.Field, +x: I.Octets, +y: I.Octets, h: {r == I.Field{x, y} : I.Field}) -> {I.bytes(r) == x : I.Octets}:
  %Equal.sym(I.Field, r, I.Field{x, y}, h) : {I.bytes(_) == x : I.Octets}
  {==}

def token_width(+a: I.Octets, h: H.yes(C.token(a))) -> H.yes(F.sized(a, 20n)):
  B.eq_true_of_and_left(F.sized(a, 20n), Bool.not(I.equal_bytes(a, List.replicate(Nat, 20n, 0n))) && F.decoded(a, D.hex(D.hex_encode(a))), h)

def integer(+x: I.Octets, +y: I.Octets, +n: Nat, hx: H.yes(C.integer(x, n)), hy: H.yes(C.integer(y, n)),
    eq: {Amount.decimal(F.pad(x)) == Amount.decimal(F.pad(y)) : String}) -> {x == y : I.Octets}:
  +a = F.pad(x)
  +b = F.pad(y)
  +u = I.equal_bytes(W.trim_zero(a), x)
  +v = I.equal_bytes(W.trim_zero(b), y)
  +p = F.sized(a, 32n)
  +q = F.sized(b, 32n)
  +l = B.eq_true_of_and_right(Nat.is_le(List.length(&2, Nat, x), n), p && u, hx)
  +r = B.eq_true_of_and_right(Nat.is_le(List.length(&2, Nat, y), n), q && v, hy)
  %A.exact(W.trim_zero(a), x, B.eq_true_of_and_right(p, u, l)) : {_ == y : I.Octets}
  %A.exact(W.trim_zero(b), y, B.eq_true_of_and_right(q, v, r)) : {W.trim_zero(a) == _ : I.Octets}
  Equal.cong(I.Octets, I.Octets, z => W.trim_zero(z), a, b, H.decimal(a, b, B.eq_true_of_and_left(p, u, l), B.eq_true_of_and_left(q, v, r), eq))

def address(+x: I.Octets, ok: H.yes(C.token(x))) -> {D.hex(D.hex_encode(x)) == Some{x} : Maybe<&2, I.Octets>}:
  +decoded = F.decoded(x, D.hex(D.hex_encode(x)))
  +nonzero = Bool.not(I.equal_bytes(x, List.replicate(Nat, 20n, 0n)))
  H.read_address(x, D.hex(D.hex_encode(x)), B.eq_true_of_and_right(nonzero, decoded, B.eq_true_of_and_right(F.sized(x, 20n), nonzero && decoded, ok)))

def allowed(+facts: Facts.Facts, +r: R.Rules, +own: String, +ctx: Gate.Context) -> Bool:
  Decision.empty(Gate.check(Gate.Reasons, Some{Gate.Evidence{facts, own, []}}, r, errors => errors, _ => _ => _ => f => f(ctx)))

def integers(+n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets, +h: H.yes(C.fees(n, t, c, g))) ->
    H.yes(C.integer(n, 8n)) & H.yes(C.integer(t, 32n)) & H.yes(C.integer(c, 32n)) & H.yes(C.integer(g, 8n)):
  +nt = C.integer(n, 8n) && C.integer(t, 32n)
  +cg = C.integer(c, 32n) && C.integer(g, 8n)
  limits = I.ordered(n, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]) && (I.ordered(t, c) && I.ordered([82n, 8n], g))
  +ints = B.eq_true_of_and_left(nt && cg, limits, h)
  +u = B.eq_true_of_and_left(nt, cg, ints)
  +v = B.eq_true_of_and_right(nt, cg, ints)
  (B.eq_true_of_and_left(C.integer(n, 8n), C.integer(t, 32n), u), B.eq_true_of_and_right(C.integer(n, 8n), C.integer(t, 32n), u),
   B.eq_true_of_and_left(C.integer(c, 32n), C.integer(g, 8n), v), B.eq_true_of_and_right(C.integer(c, 32n), C.integer(g, 8n), v))

def ceiling(+domain: String, +id: String, +recipient: String, +amount: Word(256n), +r: R.Rules, +signer: String, +fee: Word(256n), +own: String,
    +ctx: Gate.Context, +cap: Word(256n), hit: {G.cap_for(R.find(r, id)) == Some{cap} : Maybe<&2, Word(256n)>},
    ok: {allowed(Facts.Facts{domain, signer, R.Transfer{}, id, [Facts.Payment{recipient, amount}], fee}, r, own, ctx) == True{} : Bool}) ->
    {Nat.is_le(Sum.value(amount), Sum.value(cap)) == True{} : Bool}:
  +facts : Facts.Facts = Facts.Facts{domain, signer, R.Transfer{}, id, [Facts.Payment{recipient, amount}], fee}
  +e : Maybe<&2, Gate.Evidence> = Some{Gate.Evidence{facts, own, []}}
  +m = Facts.total([Facts.Payment{recipient, amount}])
  %G.charge(False{}, recipient, amount, cap) : {_ == True{} : Bool}
  G.necessary(m, r, id, fee, own, ctx, cap, hit, B.eq_true_of_and_right(Allow.allowed(r, facts), Decision.amounts(m, r, id, fee, own, ctx),
    (%Decision.checks_exactly(e, r, ctx) : {_ == True{} : Bool}; ok)))
