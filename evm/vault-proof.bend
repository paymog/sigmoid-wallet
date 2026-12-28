import Base
import ./vault.bend as V
import ./envelope.bend as E
import ./envelope-proof.bend as L
import ./intent.bend as I
import ./review-field.bend as F
import ./review-field-proof.bend as H
import bend-mathlib@0.8.0.0/bool.bend as B
import ./policy.bend as Policy
import ./PROOF.bend as P
import ./encode.bend as C
import ../wallet/evm-auth-proof.bend as A

def permitted(+s: I.Octets, +v: I.Octets, +a: I.Octets, p: V.Terms) -> Bool:
  V.Terms{+n, +t, +c, +g, _, +x} = p
  widths = (L.number(n, 8n) && L.number(t, 32n)) && (L.number(c, 32n) && L.number(g, 8n))
  limits = I.ordered(n, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]) && (I.ordered(t, c) && I.ordered([82n, 8n], g))
  signer = F.sized(s, 20n) && Bool.not(I.equal_bytes(s, List.replicate(Nat, 20n, 0n)))
  pair = (L.contract(v) && L.contract(a)) && (Bool.not(I.equal_bytes(v, a)) && signer)
  distinct = Bool.not(I.equal_bytes(s, v)) && Bool.not(I.equal_bytes(s, a))
  amount = F.sized(x, 32n) && Bool.not(I.equal_bytes(x, List.replicate(Nat, 32n, 0n)))
  (widths && limits) && ((pair && distinct) && amount)

def rules(s: I.Octets, v: I.Octets, a: I.Octets, +p: V.Terms, fee: Word(256n)) -> Type:
  V.Terms{_, _, c, g, _, _} = p
  H.yes(permitted(s, v, a, p)) & {Policy.cost(g, c) == Some{fee} : Maybe<&2, Word(256n)>}

def data(redeem: Bool, +s: I.Octets, x: I.Octets) -> I.Octets:
  match redeem:
    case False{}: 68n <> 110n <> 85n <> 63n <> 101n <> E.join(x, E.join(List.replicate(Nat, 12n, 0n), E.join(s, [192n])))
    case True{}: 100n <> 186n <> 8n <> 118n <> 82n <> E.join(x, E.join(List.replicate(Nat, 12n, 0n), E.join(s, E.join(List.replicate(Nat, 12n, 0n), E.join(s, [192n])))))

def canonical(net: I.Network, s: I.Octets, v: I.Octets, p: V.Terms) -> I.Octets:
  V.Terms{n, t, c, g, r, x} = p
  tail : I.Octets = 148n <> E.join(v, 128n <> 184n <> data(r, s, x))
  +payload = C.int_then(I.chain(net), C.int_then(n, C.int_then(t, C.int_then(c, C.int_then(g, tail)))))
  2n <> 248n <> List.length(&2, Nat, payload) <> payload

# A different owner, dirty padding or one extra byte changes the canonical request.
law exact:
  for +bytes: I.Octets
  for +net: I.Network
  for +s: I.Octets
  for +v: I.Octets
  for +a: I.Octets
  for +p: V.Terms
  for +fee: Word(256n)
  ({V.decide(bytes, net, s, v, a) == Some{V.Request{p, fee}} : V.Decision} ->
    {bytes == canonical(net, s, v, p) : I.Octets} & rules(s, v, a, p, fee)) &
  (rules(s, v, a, p, fee) -> {V.decide(canonical(net, s, v, p), net, s, v, a) == Some{V.Request{p, fee}} : V.Decision})

def shown(+s: I.Octets, +v: I.Octets, +a: I.Octets, +n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets, +r: Bool, +x: I.Octets,
    +ok: H.yes(V.valid(s, v, a, V.Terms{n, t, c, g, r, x}))) ->
    H.yes(E.fees(n, t, c, g)) & H.yes(E.token(v)) & H.yes(E.token(a)) & H.yes(F.sized(x, 32n)):
  +fees = E.fees(n, t, c, g)
  +pair = E.pair(s, v, a)
  +diff = Bool.not(I.equal_bytes(s, v)) && Bool.not(I.equal_bytes(s, a))
  +nz = Bool.not(I.equal_bytes(x, List.replicate(Nat, 32n, 0n)))
  +amount = F.sized(x, 32n) && nz
  +all = B.eq_true_of_and_right(fees, (pair && diff) && amount, ok)
  pins = B.eq_true_of_and_left(pair, diff, B.eq_true_of_and_left(pair && diff, amount, all))
  who = F.sized(s, 20n) && Bool.not(I.equal_bytes(s, List.replicate(Nat, 20n, 0n)))
  +tokens = B.eq_true_of_and_left(E.token(v) && E.token(a), Bool.not(I.equal_bytes(v, a)) && who, pins)
  (B.eq_true_of_and_left(fees, (pair && diff) && amount, ok), B.eq_true_of_and_left(E.token(v), E.token(a), tokens),
    B.eq_true_of_and_right(E.token(v), E.token(a), tokens), B.eq_true_of_and_left(F.sized(x, 32n), nz, B.eq_true_of_and_right(pair && diff, amount, all)))

def amount(+x: I.Octets, +rest: I.Octets, ok: H.yes(F.sized(x, 32n))) -> {List.take(&2, Nat, List.drop(&2, Nat, E.join(x, rest), 0n), 32n) == x : I.Octets}:
  %L.width(x, 32n, ok) : {List.take(&2, Nat, List.drop(&2, Nat, E.join(x, rest), 0n), _) == x : I.Octets}
  %Equal.sym(I.Octets, List.drop(&2, Nat, E.join(x, rest), 0n), E.join(x, rest), P.drop_zero(E.join(x, rest))) : {List.take(&2, Nat, _, List.length(&2, Nat, x)) == x : I.Octets}
  P.take_append(x, rest)

def recover_action(+s: I.Octets, +r: Bool, +x: I.Octets) -> {V.action(128n <> 184n <> V.call(r, s, x)) == r : Bool}:
  match r:
    case False{}: {==}
    case True{}: {==}

def recover_call(+s: I.Octets, +r: Bool, +x: I.Octets, ok: H.yes(F.sized(x, 32n))) ->
    {List.take(&2, Nat, List.drop(&2, Nat, V.call(r, s, x), 5n), 32n) == x : I.Octets}:
  match r:
    case False{}: amount(x, E.address(s, [192n]), ok)
    case True{}: amount(x, E.address(s, E.address(s, [192n])), ok)

def after(+u: I.Field, +g: I.Octets, +v: I.Octets, +tail: I.Octets, h: {u == I.Field{g, C.addr_then(v, tail)} : I.Field}, hv: H.yes(F.sized(v, 20n))) ->
    {I.rest(E.split(List.drop(&2, Nat, I.rest(u), 1n), 20n)) == tail : I.Octets}:
  %Equal.sym(I.Field, u, I.Field{g, C.addr_then(v, tail)}, h) : {I.rest(E.split(List.drop(&2, Nat, I.rest(_), 1n), 20n)) == tail : I.Octets}
  %Equal.sym(I.Octets, List.drop(&2, Nat, E.join(v, tail), 0n), E.join(v, tail), P.drop_zero(E.join(v, tail))) : {I.rest(E.split(_, 20n)) == tail : I.Octets}
  %L.width(v, 20n, hv) : {I.rest(E.split(E.join(v, tail), _)) == tail : I.Octets}
  P.drop_append(v, tail)

def recover(+net: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets, +r: Bool, +x: I.Octets,
    h: H.yes(E.fees(n, t, c, g)) & H.yes(E.token(v)) & H.yes(E.token(a)) & H.yes(F.sized(x, 32n))) ->
    {V.candidate(V.raw(net, s, v, V.Terms{n, t, c, g, r, x})) == V.Terms{n, t, c, g, r, x} : V.Terms}:
  (_, hv, _, hx) = h
  +p : V.Terms = V.Terms{n, t, c, g, r, x}
  +tail : I.Octets = 128n <> 184n <> V.call(r, s, x)
  +rg = C.addr_then(v, tail)
  +rc = C.int_then(g, rg)
  +rt = C.int_then(c, rc)
  +rn = C.int_then(t, rt)
  +ri = C.int_then(n, rn)
  +id = I.chain(net)
  +fields = C.int_then(id, ri)
  +u = E.scalar(List.drop(&2, Nat, fields, 0n))
  +u0 = E.scalar(I.rest(u))
  +u1 = E.scalar(I.rest(u0))
  +u2 = E.scalar(I.rest(u1))
  +u3 = E.scalar(I.rest(u2))
  +first : {u == I.Field{id, ri} : I.Field} = (%Equal.sym(I.Octets, List.drop(&2, Nat, fields, 0n), fields, P.drop_zero(fields)) : {E.scalar(_) == I.Field{id, ri} : I.Field}; L.scalar(id, ri))
  +h0 = L.read_scalar(u, id, n, rn, first)
  +h1 = L.read_scalar(u0, n, t, rt, h0)
  +h2 = L.read_scalar(u1, t, c, rc, h1)
  +h3 = L.read_scalar(u2, c, g, rg, h2)
  +bytes = V.raw(net, s, v, p)
  +args = recover_call(s, r, x, hx)
  %L.found(u0, n, rn, h0) : {V.candidate(bytes) == V.Terms{_, t, c, g, r, x} : V.Terms}
  %L.found(u1, t, rt, h1) : {V.candidate(bytes) == V.Terms{I.bytes(u0), _, c, g, r, x} : V.Terms}
  %L.found(u2, c, rc, h2) : {V.candidate(bytes) == V.Terms{I.bytes(u0), I.bytes(u1), _, g, r, x} : V.Terms}
  %L.found(u3, g, rg, h3) : {V.candidate(bytes) == V.Terms{I.bytes(u0), I.bytes(u1), I.bytes(u2), _, r, x} : V.Terms}
  %recover_action(s, r, x) : {V.candidate(bytes) == V.Terms{I.bytes(u0), I.bytes(u1), I.bytes(u2), I.bytes(u3), _, x} : V.Terms}
  %args : {V.candidate(bytes) == V.Terms{I.bytes(u0), I.bytes(u1), I.bytes(u2), I.bytes(u3), V.action(tail), _} : V.Terms}
  %after(u3, g, v, tail, h3, L.token_width(v, hv)) : {V.candidate(bytes) == V.Terms{I.bytes(u0), I.bytes(u1), I.bytes(u2), I.bytes(u3), V.action(_), List.take(&2, Nat, List.drop(&2, Nat, _, 7n), 32n)} : V.Terms}
  {==}

def extract(+net: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +p: V.Terms, ok: H.yes(V.valid(s, v, a, p))) ->
    {V.candidate(V.raw(net, s, v, p)) == p : V.Terms}:
  V.Terms{n, t, c, g, r, x} = p
  recover(net, s, v, a, n, t, c, g, r, x, shown(s, v, a, n, t, c, g, r, x, ok))

def result(-p: V.Terms, -fee: Word(256n), m: V.Decision) -> Type:
  match m:
    case None{}: Empty
    case Some{V.Request{x, f}}: {x == p : V.Terms} & {Some{f} == Some{fee} : Maybe<&2, Word(256n)>}

def present(+p: V.Terms, +fee: Word(256n), +m: V.Decision, h: {m == Some{V.Request{p, fee}} : V.Decision}) -> result(p, fee, m):
  %Equal.sym(V.Decision, m, Some{V.Request{p, fee}}, h) : result(p, fee, _)
  ({==}, {==})

def mapped(+p: V.Terms, +fee: Word(256n), +x: V.Terms, +m: Maybe<&2, Word(256n)>,
    h: result(p, fee, Maybe.map(&2, Word(256n), V.Request, f => V.Request{x, f}, m))) ->
    {x == p : V.Terms} & {m == Some{fee} : Maybe<&2, Word(256n)>}:
  match m:
    case None{}: Empty.absurd({x == p : V.Terms} & {m == Some{fee} : Maybe<&2, Word(256n)>}, h)
    case Some{_}: h

def accepted(+p: V.Terms, +fee: Word(256n), +x: V.Terms, +ok: Bool, h: result(p, fee, V.accept(ok, x))) ->
    H.yes(ok) & {x == p : V.Terms} & {V.cost(x) == Some{fee} : Maybe<&2, Word(256n)>}:
  match ok:
    case False{}: Empty.absurd(H.yes(ok) & {x == p : V.Terms} & {V.cost(x) == Some{fee} : Maybe<&2, Word(256n)>}, h)
    case True{}: ({==}, mapped(p, fee, x, V.cost(x), h))

def checked(+raw: I.Octets, +net: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +p: V.Terms, +fee: Word(256n), +x: V.Terms,
    h: H.yes(V.valid(s, v, a, x) && I.equal_bytes(raw, V.raw(net, s, v, x))) & {x == p : V.Terms} & {V.cost(x) == Some{fee} : Maybe<&2, Word(256n)>}) ->
    {raw == V.raw(net, s, v, p) : I.Octets} & H.yes(V.valid(s, v, a, p)) & {V.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}:
  (+ok, eq, cost) = h
  +valid = V.valid(s, v, a, x)
  +same = I.equal_bytes(raw, V.raw(net, s, v, x))
  %eq : {raw == V.raw(net, s, v, _) : I.Octets} & H.yes(V.valid(s, v, a, _)) & {V.cost(_) == Some{fee} : Maybe<&2, Word(256n)>}
  (A.exact(raw, V.raw(net, s, v, x), B.eq_true_of_and_right(valid, same, ok)), B.eq_true_of_and_left(valid, same, ok), cost)

def sound(+raw: I.Octets, +net: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +p: V.Terms, +fee: Word(256n), h: {V.decide(raw, net, s, v, a) == Some{V.Request{p, fee}} : V.Decision}) ->
    {raw == V.raw(net, s, v, p) : I.Octets} & H.yes(V.valid(s, v, a, p)) & {V.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}:
  +x = V.candidate(raw)
  +ok = V.valid(s, v, a, x) && I.equal_bytes(raw, V.raw(net, s, v, x))
  checked(raw, net, s, v, a, p, fee, x, accepted(p, fee, x, ok, present(p, fee, V.accept(ok, x), h)))

def complete(+net: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +p: V.Terms, +fee: Word(256n), +valid: H.yes(V.valid(s, v, a, p)), cost: {V.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}) ->
    {V.decide(V.raw(net, s, v, p), net, s, v, a) == Some{V.Request{p, fee}} : V.Decision}:
  +raw = V.raw(net, s, v, p)
  %Equal.sym(V.Terms, V.candidate(raw), p, extract(net, s, v, a, p, valid)) : {V.check(raw, net, s, v, a, _) == Some{V.Request{p, fee}} : V.Decision}
  +ok = V.valid(s, v, a, p) && I.equal_bytes(raw, raw)
  %Equal.sym(Bool, ok, True{}, H.both(V.valid(s, v, a, p), I.equal_bytes(raw, raw), valid, A.refl(raw))) : {V.accept(_, p) == Some{V.Request{p, fee}} : V.Decision}
  %Equal.sym(Maybe<&2, Word(256n)>, V.cost(p), Some{fee}, cost) : {Maybe.map(&2, Word(256n), V.Request, f => V.Request{p, f}, _) == Some{V.Request{p, fee}} : V.Decision}
  {==}

def backward(+net: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +p: V.Terms, +fee: Word(256n), h: rules(s, v, a, p, fee)) ->
    {V.decide(V.raw(net, s, v, p), net, s, v, a) == Some{V.Request{p, fee}} : V.Decision}:
  V.Terms{_, _, _, _, _, _} = p
  (ok, cost) = h
  complete(net, s, v, a, p, fee, ok, cost)

def exact(bytes, net, s, v, a, p, fee):
  V.Terms{_, _, _, _, r, _} = p
  match r:
    case True{}: (sound(bytes, net, s, v, a, p, fee), backward(net, s, v, a, p, fee))
    case False{}: (sound(bytes, net, s, v, a, p, fee), backward(net, s, v, a, p, fee))
