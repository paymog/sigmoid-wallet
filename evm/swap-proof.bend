import Base
import ./swap.bend as S
import ./intent.bend as I
import ./wire.bend as W
import ./policy.bend as Policy
import ./review-field.bend as F
import ../decoding.bend as D
import ./uniswap.bend as U
import ./PROOF.bend as L
import ../wallet/evm-auth-proof.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import ./review-field-proof.bend as H
import ./encode.bend as E

def number(+x: I.Octets, n: Nat) -> Bool:
  Nat.is_le(List.length(&2, Nat, x), n) && (F.sized(F.pad(x), 32n) && I.equal_bytes(W.trim_zero(F.pad(x)), x))

def contract(+x: I.Octets) -> Bool:
  F.sized(x, 20n) && (Bool.not(I.equal_bytes(x, List.replicate(Nat, 20n, 0n))) && F.decoded(x, D.hex(D.hex_encode(x))))

def permitted(+s: I.Octets, p: S.Terms) -> Bool:
  S.Terms{+n, +t, +c, +g, +a, +b, +f, +d, +x, +y} = p
  widths = (number(n, 8n) && number(t, 32n)) && (number(c, 32n) && number(g, 8n))
  limits = I.ordered(n, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]) && (I.ordered(t, c) && I.ordered([82n, 8n], g))
  recipient = F.sized(s, 20n) && Bool.not(I.equal_bytes(s, List.replicate(Nat, 20n, 0n)))
  tokens = (contract(a) && contract(b)) && (Bool.not(I.equal_bytes(a, b)) && recipient)
  words = (F.sized(f, 32n) && F.sized(d, 32n)) && (F.sized(x, 32n) && F.sized(y, 32n))
  pool = I.equal_bytes(f, F.pad([100n])) || I.equal_bytes(f, F.pad([1n, 244n])) || I.equal_bytes(f, F.pad([11n, 184n])) || I.equal_bytes(f, F.pad([39n, 16n]))
  seconds = I.equal_bytes(List.take(&2, Nat, d, 28n), List.replicate(Nat, 28n, 0n))
  +zero = List.replicate(Nat, 32n, 0n)
  positive = Bool.not(I.equal_bytes(x, zero)) && Bool.not(I.equal_bytes(y, zero))
  (widths && limits) && (tokens && (words && ((pool && seconds) && positive)))

def rules(net: I.Network, s: I.Octets, +p: S.Terms, fee: Word(256n)) -> Type:
  S.Terms{_, _, c, g, _, _, _, _, _, _} = p
  {net == I.Ethereum{} : I.Network} & H.yes(permitted(s, p)) & {Policy.cost(g, c) == Some{fee} : Maybe<&2, Word(256n)>}

# Independent wire layout: type 2, chain 1, router, zero value, 260-byte
# exactInputSingle call, zero price limit and empty access list.
def canonical(s: I.Octets, p: S.Terms) -> I.Octets:
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  +pad = List.replicate(Nat, 12n, 0n)
  end = S.join(d, S.join(x, S.join(y, List.replicate(Nat, 32n, 0n))))
  args = S.join(pad, S.join(a, S.join(pad, S.join(b, S.join(f, S.join(pad, S.join(s, end)))))))
  call : I.Octets = 65n <> 75n <> 243n <> 137n <> args
  tail : I.Octets = 148n <> S.join(U.destination(), 128n <> 185n <> 1n <> 4n <> S.join(call, [192n]))
  +payload : I.Octets = 1n <> E.int_then(n, E.int_then(t, E.int_then(c, E.int_then(g, tail))))
  2n <> 249n <> 1n <> Nat.sub(List.length(&2, Nat, payload), 256n) <> payload

# A multicall wrapper, dirty padding, a different recipient or router, value 1,
# a price limit or a trailing byte cannot survive canonical reconstruction.
law exact:
  for +raw: I.Octets
  for +net: I.Network
  for +s: I.Octets
  for +p: S.Terms
  for +fee: Word(256n)
  ({S.decide(raw, net, s) == Some{S.Swap{p, fee}} : S.Decision} ->
    {raw == canonical(s, p) : I.Octets} & rules(net, s, p, fee)) &
  (rules(net, s, p, fee) -> {S.decide(canonical(s, p), net, s) == Some{S.Swap{p, fee}} : S.Decision})

def split(+x: I.Octets, +y: I.Octets) -> {S.split(S.join(x, y), List.length(&2, Nat, x)) == I.Field{x, y} : I.Field}:
  +n = List.length(&2, Nat, x)
  +xs = S.join(x, y)
  %L.take_append(x, y) : {S.split(xs, n) == I.Field{_, y} : I.Field}
  %L.drop_append(x, y) : {S.split(xs, n) == I.Field{List.take(&2, Nat, xs, n), _} : I.Field}
  {==}

def large(+x: I.Octets, +y: I.Octets) -> {S.scalar((128n+List.length(&2, Nat, x)) <> S.join(x, y)) == I.Field{x, y} : I.Field}:
  match x:
    case Nil{}: split([], y)
    case h <> t: split(h <> t, y)

def single(+small: Bool, +x: Nat, +y: I.Octets, h: {Nat.is_lt(x, 128n) == small : Bool}) ->
    {S.scalar(S.join(Bool.pick(I.Octets, small, [x], [129n, x]), y)) == I.Field{[x], y} : I.Field}:
  match small:
    case False{}: large([x], y)
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(x, 128n), True{}, h) : {S.tagged(_, x, y) == I.Field{[x], y} : I.Field}
      {==}

def scalar(+x: I.Octets, +y: I.Octets) -> {S.scalar(E.int_then(x, y)) == I.Field{x, y} : I.Field}:
  match x:
    case Nil{}: large([], y)
    case h <> Nil{}: single(Nat.is_lt(h, 128n), h, y, {==})
    case h <> k <> rest: large(x, y)

def assoc(+a: I.Octets, +b: I.Octets, +c: I.Octets) -> {S.join(S.join(a, b), c) == S.join(a, S.join(b, c)) : I.Octets}:
  match a:
    case Nil{}: {==}
    case h <> t:
      %assoc(t, b, c) : {S.join(S.join(a, b), c) == (h <> _) : I.Octets}
      {==}

def width(+x: I.Octets, +n: Nat, ok: H.yes(F.sized(x, n))) -> {List.length(&2, Nat, x) == n : Nat}:
  +m = List.length(&2, Nat, x)
  N.eq_of_is_eq(m, n, B.eq_true_of_and_right(F.digits(x), Nat.is_eq(m, n), ok))

def word(+x: I.Octets, +y: I.Octets, +n: Nat, ok: H.yes(F.sized(x, n))) ->
    {S.split(S.join(S.join(x, y), [192n]), n) == I.Field{x, S.join(y, [192n])} : I.Field}:
  %width(x, n, ok) : {S.split(S.join(S.join(x, y), [192n]), _) == I.Field{x, S.join(y, [192n])} : I.Field}
  %Equal.sym(I.Octets, S.join(S.join(x, y), [192n]), S.join(x, S.join(y, [192n])), assoc(x, y, [192n])) :
    {S.split(_, List.length(&2, Nat, x)) == I.Field{x, S.join(y, [192n])} : I.Field}
  split(x, S.join(y, [192n]))

def read_scalar(+r: I.Field, +prev: I.Octets, +x: I.Octets, +rest: I.Octets,
    h: {r == I.Field{prev, E.int_then(x, rest)} : I.Field}) -> {S.scalar(I.rest(r)) == I.Field{x, rest} : I.Field}:
  %Equal.sym(I.Field, r, I.Field{prev, E.int_then(x, rest)}, h) : {S.scalar(I.rest(_)) == I.Field{x, rest} : I.Field}
  scalar(x, rest)

def read_word(+r: I.Field, +prev: I.Octets, +tail: I.Octets, +skip: Nat, +x: I.Octets, +rest: I.Octets, +n: Nat,
    h: {r == I.Field{prev, tail} : I.Field}, start: {List.drop(&2, Nat, tail, skip) == S.join(S.join(x, rest), [192n]) : I.Octets},
    ok: H.yes(F.sized(x, n))) -> {S.split(List.drop(&2, Nat, I.rest(r), skip), n) == I.Field{x, S.join(rest, [192n])} : I.Field}:
  %Equal.sym(I.Field, r, I.Field{prev, tail}, h) : {S.split(List.drop(&2, Nat, I.rest(_), skip), n) == I.Field{x, S.join(rest, [192n])} : I.Field}
  %Equal.sym(I.Octets, List.drop(&2, Nat, tail, skip), S.join(S.join(x, rest), [192n]), start) : {S.split(_, n) == I.Field{x, S.join(rest, [192n])} : I.Field}
  word(x, rest, n, ok)

def next(+r: I.Field, +prev: I.Octets, +x: I.Octets, +rest: I.Octets,
    h: {r == I.Field{prev, S.join(S.join(x, rest), [192n])} : I.Field}, ok: H.yes(F.sized(x, 32n))) ->
    {S.split(I.rest(r), 32n) == I.Field{x, S.join(rest, [192n])} : I.Field}:
  %Equal.sym(I.Field, r, I.Field{prev, S.join(S.join(x, rest), [192n])}, h) : {S.split(I.rest(_), 32n) == I.Field{x, S.join(rest, [192n])} : I.Field}
  word(x, rest, 32n, ok)

def found(+r: I.Field, +x: I.Octets, +y: I.Octets, h: {r == I.Field{x, y} : I.Field}) -> {I.bytes(r) == x : I.Octets}:
  %Equal.sym(I.Field, r, I.Field{x, y}, h) : {I.bytes(_) == x : I.Octets}
  {==}

def token_width(+a: I.Octets, h: H.yes(S.token(a))) -> H.yes(F.sized(a, 20n)):
  B.eq_true_of_and_left(F.sized(a, 20n), Bool.not(I.equal_bytes(a, List.replicate(Nat, 20n, 0n))) && F.decoded(a, D.hex(D.hex_encode(a))), h)

def Abi(s: I.Octets, a: I.Octets, b: I.Octets, f: I.Octets, d: I.Octets, x: I.Octets, y: I.Octets) -> Type:
  H.yes(F.sized(s, 20n)) & H.yes(S.token(a)) & H.yes(S.token(b)) & H.yes(F.sized(f, 32n)) &
  H.yes(F.sized(d, 32n)) & H.yes(F.sized(x, 32n)) & H.yes(F.sized(y, 32n))

def sizes(+s: I.Octets, +a: I.Octets, +b: I.Octets, +f: I.Octets, +d: I.Octets, +x: I.Octets, +y: I.Octets,
    +ok: H.yes(S.pair(s, a, b) && S.amounts(f, d, x, y))) ->
    Abi(s, a, b, f, d, x, y):
  +addr = B.eq_true_of_and_left(S.pair(s, a, b), S.amounts(f, d, x, y), ok)
  +words = B.eq_true_of_and_right(S.pair(s, a, b), S.amounts(f, d, x, y), ok)
  +nz = Bool.not(I.equal_bytes(s, List.replicate(Nat, 20n, 0n)))
  +who = F.sized(s, 20n) && nz
  +diff = Bool.not(I.equal_bytes(a, b))
  +ab = S.token(a) && S.token(b)
  +tokens = B.eq_true_of_and_left(ab, diff && who, addr)
  owner = B.eq_true_of_and_right(diff, who, B.eq_true_of_and_right(ab, diff && who, addr))
  +fd = F.sized(f, 32n) && F.sized(d, 32n)
  +xy = F.sized(x, 32n) && F.sized(y, 32n)
  +zero = List.replicate(Nat, 32n, 0n)
  more = (S.tier(f) && I.equal_bytes(List.take(&2, Nat, d, 28n), List.replicate(Nat, 28n, 0n))) && (Bool.not(I.equal_bytes(x, zero)) && Bool.not(I.equal_bytes(y, zero)))
  +all = B.eq_true_of_and_left(fd && xy, more, words)
  +u = B.eq_true_of_and_left(fd, xy, all)
  +v = B.eq_true_of_and_right(fd, xy, all)
  (B.eq_true_of_and_left(F.sized(s, 20n), nz, owner),
   B.eq_true_of_and_left(S.token(a), S.token(b), tokens), B.eq_true_of_and_right(S.token(a), S.token(b), tokens),
   B.eq_true_of_and_left(F.sized(f, 32n), F.sized(d, 32n), u), B.eq_true_of_and_right(F.sized(f, 32n), F.sized(d, 32n), u),
   B.eq_true_of_and_left(F.sized(x, 32n), F.sized(y, 32n), v), B.eq_true_of_and_right(F.sized(x, 32n), F.sized(y, 32n), v))

def recover(+s: I.Octets, +n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets, +a: I.Octets, +b: I.Octets, +f: I.Octets, +d: I.Octets, +x: I.Octets, +y: I.Octets,
    lengths: Abi(s, a, b, f, d, x, y)) ->
    {S.candidate(S.raw(s, S.Terms{n, t, c, g, a, b, f, d, x, y})) == S.Terms{n, t, c, g, a, b, f, d, x, y} : S.Terms}:
  (hs, ta, tb, hf, hd, hx, hy) = lengths
  ha = token_width(a, ta)
  hb = token_width(b, tb)
  +p : S.Terms = S.Terms{n, t, c, g, a, b, f, d, x, y}
  +ry = List.replicate(Nat, 32n, 0n)
  +rx = S.join(y, ry)
  +rd = S.join(x, rx)
  +rs = S.join(d, rd)
  +rf = S.address(s, rs)
  +rb = S.join(f, rf)
  +ra = S.address(b, rb)
  +rg = E.addr_then(U.destination(), 128n <> 185n <> 1n <> 4n <> S.join(S.call(s, a, b, f, d, x, y), [192n]))
  +rc = E.int_then(g, rg)
  +rt = E.int_then(c, rc)
  +rn = E.int_then(t, rt)
  +v0 = S.scalar(List.drop(&2, Nat, E.int_then(n, rn), 0n))
  +v1 = S.scalar(I.rest(v0))
  +v2 = S.scalar(I.rest(v1))
  +v3 = S.scalar(I.rest(v2))
  +v4 = S.split(List.drop(&2, Nat, I.rest(v3), 41n), 20n)
  +v5 = S.split(List.drop(&2, Nat, I.rest(v4), 12n), 20n)
  +v6 = S.split(I.rest(v5), 32n)
  +v7 = S.split(List.drop(&2, Nat, I.rest(v6), 32n), 32n)
  +v8 = S.split(I.rest(v7), 32n)
  +v9 = S.split(I.rest(v8), 32n)
  +e0 : {v0 == I.Field{n, rn} : I.Field} = (%Equal.sym(I.Octets, List.drop(&2, Nat, E.int_then(n, rn), 0n), E.int_then(n, rn), L.drop_zero(E.int_then(n, rn))) : {S.scalar(_) == I.Field{n, rn} : I.Field}; scalar(n, rn))
  +e1 = read_scalar(v0, n, t, rt, e0)
  +e2 = read_scalar(v1, t, c, rc, e1)
  +e3 = read_scalar(v2, c, g, rg, e2)
  +e4 = read_word(v3, g, rg, 41n, a, ra, 20n, e3, L.drop_zero(S.join(S.join(a, ra), [192n])), ha)
  +e5 = read_word(v4, a, S.join(ra, [192n]), 12n, b, rb, 20n, e4, L.drop_zero(S.join(S.join(b, rb), [192n])), hb)
  +e6 = next(v5, b, f, rf, e5, hf)
  +e7 = read_word(v6, f, S.join(rf, [192n]), 32n, d, rd, 32n, e6, Equal.cong(I.Field, I.Octets, I.rest, S.split(S.join(S.join(s, rs), [192n]), 20n), I.Field{s, S.join(rs, [192n])}, word(s, rs, 20n, hs)), hd)
  +e8 = next(v7, d, x, rx, e7, hx)
  e9 = next(v8, x, y, ry, e8, hy)
  %found(v0, n, rn, e0) : {S.candidate(S.raw(s, p)) == S.Terms{_, t, c, g, a, b, f, d, x, y} : S.Terms}
  %found(v1, t, rt, e1) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), _, c, g, a, b, f, d, x, y} : S.Terms}
  %found(v2, c, rc, e2) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), _, g, a, b, f, d, x, y} : S.Terms}
  %found(v3, g, rg, e3) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), I.bytes(v2), _, a, b, f, d, x, y} : S.Terms}
  %found(v4, a, S.join(ra, [192n]), e4) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), I.bytes(v2), I.bytes(v3), _, b, f, d, x, y} : S.Terms}
  %found(v5, b, S.join(rb, [192n]), e5) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), I.bytes(v2), I.bytes(v3), I.bytes(v4), _, f, d, x, y} : S.Terms}
  %found(v6, f, S.join(rf, [192n]), e6) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), I.bytes(v2), I.bytes(v3), I.bytes(v4), I.bytes(v5), _, d, x, y} : S.Terms}
  %found(v7, d, S.join(rd, [192n]), e7) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), I.bytes(v2), I.bytes(v3), I.bytes(v4), I.bytes(v5), I.bytes(v6), _, x, y} : S.Terms}
  %found(v8, x, S.join(rx, [192n]), e8) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), I.bytes(v2), I.bytes(v3), I.bytes(v4), I.bytes(v5), I.bytes(v6), I.bytes(v7), _, y} : S.Terms}
  %found(v9, y, S.join(ry, [192n]), e9) : {S.candidate(S.raw(s, p)) == S.Terms{I.bytes(v0), I.bytes(v1), I.bytes(v2), I.bytes(v3), I.bytes(v4), I.bytes(v5), I.bytes(v6), I.bytes(v7), I.bytes(v8), _} : S.Terms}
  {==}

def extract(+s: I.Octets, +p: S.Terms, h: H.yes(S.valid(s, p))) -> {S.candidate(S.raw(s, p)) == p : S.Terms}:
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  ok = B.eq_true_of_and_right(S.fees(n, t, c, g), S.pair(s, a, b) && S.amounts(f, d, x, y), h)
  recover(s, n, t, c, g, a, b, f, d, x, y, sizes(s, a, b, f, d, x, y, ok))

def result(-p: S.Terms, -fee: Word(256n), m: S.Decision) -> Type:
  match m:
    case None{}: Empty
    case Some{S.Swap{x, f}}: {x == p : S.Terms} & {Some{f} == Some{fee} : Maybe<&2, Word(256n)>}

def present(+p: S.Terms, +fee: Word(256n), +m: S.Decision, h: {m == Some{S.Swap{p, fee}} : S.Decision}) -> result(p, fee, m):
  %Equal.sym(S.Decision, m, Some{S.Swap{p, fee}}, h) : result(p, fee, _)
  ({==}, {==})

def mapped(+p: S.Terms, +fee: Word(256n), +x: S.Terms, +m: Maybe<&2, Word(256n)>,
    h: result(p, fee, Maybe.map(&2, Word(256n), S.Swap, f => S.Swap{x, f}, m))) ->
    {x == p : S.Terms} & {m == Some{fee} : Maybe<&2, Word(256n)>}:
  match m:
    case None{}: Empty.absurd({x == p : S.Terms} & {m == Some{fee} : Maybe<&2, Word(256n)>}, h)
    case Some{_}: h

def accepted(+p: S.Terms, +fee: Word(256n), +x: S.Terms, +ok: Bool, h: result(p, fee, S.accept(ok, x))) ->
    H.yes(ok) & {x == p : S.Terms} & {S.cost(x) == Some{fee} : Maybe<&2, Word(256n)>}:
  match ok:
    case False{}: Empty.absurd(H.yes(ok) & {x == p : S.Terms} & {S.cost(x) == Some{fee} : Maybe<&2, Word(256n)>}, h)
    case True{}: ({==}, mapped(p, fee, x, S.cost(x), h))

def checked(+raw: I.Octets, +s: I.Octets, +p: S.Terms, +fee: Word(256n), +x: S.Terms,
    h: H.yes(S.valid(s, x) && I.equal_bytes(raw, S.raw(s, x))) & {x == p : S.Terms} & {S.cost(x) == Some{fee} : Maybe<&2, Word(256n)>}) ->
    {raw == S.raw(s, p) : I.Octets} & H.yes(S.valid(s, p)) & {S.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}:
  (+ok, eq, cost) = h
  +v = S.valid(s, x)
  +same = I.equal_bytes(raw, S.raw(s, x))
  %eq : {raw == S.raw(s, _) : I.Octets} & H.yes(S.valid(s, _)) & {S.cost(_) == Some{fee} : Maybe<&2, Word(256n)>}
  (A.exact(raw, S.raw(s, x), B.eq_true_of_and_right(v, same, ok)), B.eq_true_of_and_left(v, same, ok), cost)

def sound(+raw: I.Octets, +s: I.Octets, +p: S.Terms, +fee: Word(256n), h: {S.decide(raw, I.Ethereum{}, s) == Some{S.Swap{p, fee}} : S.Decision}) ->
    {raw == S.raw(s, p) : I.Octets} & H.yes(S.valid(s, p)) & {S.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}:
  +x = S.candidate(raw)
  +ok = S.valid(s, x) && I.equal_bytes(raw, S.raw(s, x))
  checked(raw, s, p, fee, x, accepted(p, fee, x, ok, present(p, fee, S.accept(ok, x), h)))

def complete(+s: I.Octets, +p: S.Terms, +fee: Word(256n), +valid: H.yes(S.valid(s, p)), cost: {S.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}) ->
    {S.decide(S.raw(s, p), I.Ethereum{}, s) == Some{S.Swap{p, fee}} : S.Decision}:
  +raw = S.raw(s, p)
  %Equal.sym(S.Terms, S.candidate(raw), p, extract(s, p, valid)) : {S.check(raw, s, _) == Some{S.Swap{p, fee}} : S.Decision}
  +ok = S.valid(s, p) && I.equal_bytes(raw, raw)
  %Equal.sym(Bool, ok, True{}, H.both(S.valid(s, p), I.equal_bytes(raw, raw), valid, A.refl(raw))) : {S.accept(_, p) == Some{S.Swap{p, fee}} : S.Decision}
  %Equal.sym(Maybe<&2, Word(256n)>, S.cost(p), Some{fee}, cost) : {Maybe.map(&2, Word(256n), S.Swap, f => S.Swap{p, f}, _) == Some{S.Swap{p, fee}} : S.Decision}
  {==}

def forward(+raw: I.Octets, +s: I.Octets, +p: S.Terms, +fee: Word(256n),
    h: {raw == S.raw(s, p) : I.Octets} & H.yes(S.valid(s, p)) & {S.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}) ->
    {raw == S.raw(s, p) : I.Octets} & rules(I.Ethereum{}, s, p, fee):
  S.Terms{_, _, _, _, _, _, _, _, _, _} = p
  (eq, ok, cost) = h
  (eq, {==}, ok, cost)

def only_mainnet(+raw: I.Octets, +net: I.Network, +s: I.Octets, +p: S.Terms, +fee: Word(256n),
    h: {S.decide(raw, net, s) == Some{S.Swap{p, fee}} : S.Decision}) -> {raw == S.raw(s, p) : I.Octets} & rules(net, s, p, fee):
  match net:
    case I.Ethereum{}: forward(raw, s, p, fee, sound(raw, s, p, fee, h))
    case I.Sepolia{}: Empty.absurd({raw == S.raw(s, p) : I.Octets} & rules(net, s, p, fee), present(p, fee, None{}, h))
    case I.HyperEVM{}: Empty.absurd({raw == S.raw(s, p) : I.Octets} & rules(net, s, p, fee), present(p, fee, None{}, h))
    case I.HyperEVMMainnet{}: Empty.absurd({raw == S.raw(s, p) : I.Octets} & rules(net, s, p, fee), present(p, fee, None{}, h))
    case I.BaseMainnet{}: Empty.absurd({raw == S.raw(s, p) : I.Octets} & rules(net, s, p, fee), present(p, fee, None{}, h))
    case I.BaseSepolia{}: Empty.absurd({raw == S.raw(s, p) : I.Octets} & rules(net, s, p, fee), present(p, fee, None{}, h))

def backward(+net: I.Network, +s: I.Octets, +p: S.Terms, +fee: Word(256n), h: rules(net, s, p, fee)) ->
    {S.decide(S.raw(s, p), net, s) == Some{S.Swap{p, fee}} : S.Decision}:
  S.Terms{_, _, _, _, _, _, _, _, _, _} = p
  (main, ok, cost) = h
  %Equal.sym(I.Network, net, I.Ethereum{}, main) : {S.decide(S.raw(s, p), _, s) == Some{S.Swap{p, fee}} : S.Decision}
  complete(s, p, fee, ok, cost)

def exact(raw, net, s, p, fee):
  S.Terms{_, _, _, _, _, _, _, _, _, _} = p
  (only_mainnet(raw, net, s, p, fee), backward(net, s, p, fee))
