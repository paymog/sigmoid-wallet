import Base
import ./swap.bend as S
import ./swap-proof.bend as Q
import ./review-field.bend as F
import ./review-field-proof.bend as H
import ./intent.bend as I
import ./wire.bend as W
import ../decoding.bend as D
import ../amount.bend as Amount
import ../wallet/evm-auth-proof.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B

# Swapping token order or changing even a low bit of the minimum must be visible.
law reviewed:
  for +a: I.Octets
  for +b: I.Octets
  for +s: I.Octets
  for +x: S.Terms
  for +y: S.Terms
  for +f: Word(256n)
  for +g: Word(256n)
  for left: {S.decide(a, I.Ethereum{}, s) == Some{S.Swap{x, f}} : S.Decision}
  for right: {S.decide(b, I.Ethereum{}, s) == Some{S.Swap{y, g}} : S.Decision}
  for same: {S.lines(s, x) == S.lines(s, y) : List<&2, String>}
  {S.raw(s, x) == S.raw(s, y) : I.Octets}

def integer(+x: I.Octets, +y: I.Octets, +n: Nat, hx: H.yes(S.integer(x, n)), hy: H.yes(S.integer(y, n)),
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

def address(+x: I.Octets, ok: H.yes(S.token(x))) -> {D.hex(D.hex_encode(x)) == Some{x} : Maybe<&2, I.Octets>}:
  +decoded = F.decoded(x, D.hex(D.hex_encode(x)))
  +nonzero = Bool.not(I.equal_bytes(x, List.replicate(Nat, 20n, 0n)))
  H.read_address(x, D.hex(D.hex_encode(x)), B.eq_true_of_and_right(nonzero, decoded, B.eq_true_of_and_right(F.sized(x, 20n), nonzero && decoded, ok)))

def shown(p: S.Terms) -> Type:
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  H.yes(S.integer(n, 8n)) & H.yes(S.integer(t, 32n)) & H.yes(S.integer(c, 32n)) & H.yes(S.integer(g, 8n)) &
  H.yes(S.token(a)) & H.yes(S.token(b)) & H.yes(F.sized(f, 32n)) & H.yes(F.sized(d, 32n)) & H.yes(F.sized(x, 32n)) & H.yes(F.sized(y, 32n))

def combine(+s: I.Octets, +n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets, +a: I.Octets, +b: I.Octets,
    +f: I.Octets, +d: I.Octets, +x: I.Octets, +y: I.Octets, +h: H.yes(S.fees(n, t, c, g)), abi: Q.Abi(s, a, b, f, d, x, y)) ->
    shown(S.Terms{n, t, c, g, a, b, f, d, x, y}):
  (_, ta, tb, hf, hd, hx, hy) = abi
  +nt = S.integer(n, 8n) && S.integer(t, 32n)
  +cg = S.integer(c, 32n) && S.integer(g, 8n)
  limits = I.ordered(n, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]) && (I.ordered(t, c) && I.ordered([82n, 8n], g))
  +ints = B.eq_true_of_and_left(nt && cg, limits, h)
  +u = B.eq_true_of_and_left(nt, cg, ints)
  +v = B.eq_true_of_and_right(nt, cg, ints)
  (B.eq_true_of_and_left(S.integer(n, 8n), S.integer(t, 32n), u), B.eq_true_of_and_right(S.integer(n, 8n), S.integer(t, 32n), u),
   B.eq_true_of_and_left(S.integer(c, 32n), S.integer(g, 8n), v), B.eq_true_of_and_right(S.integer(c, 32n), S.integer(g, 8n), v),
   ta, tb, hf, hd, hx, hy)

def evidence(+s: I.Octets, +p: S.Terms, +ok: H.yes(S.valid(s, p))) -> shown(p):
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  +fees = S.fees(n, t, c, g)
  +call = S.pair(s, a, b) && S.amounts(f, d, x, y)
  combine(s, n, t, c, g, a, b, f, d, x, y, B.eq_true_of_and_left(fees, call, ok), Q.sizes(s, a, b, f, d, x, y, B.eq_true_of_and_right(fees, call, ok)))

def accepted(+raw: I.Octets, +s: I.Octets, +p: S.Terms, +fee: Word(256n),
    h: {raw == S.raw(s, p) : I.Octets} & H.yes(S.valid(s, p)) & {S.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}) -> shown(p):
  (_, ok, _) = h
  evidence(s, p, ok)

def visible(+s: I.Octets, +p: S.Terms, +q: S.Terms, left: shown(p), right: shown(q), +same: {S.lines(s, p) == S.lines(s, q) : List<&2, String>}) -> {p == q : S.Terms}:
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  S.Terms{nn, tt, cc, gg, aa, bb, ff, dd, xx, yy} = q
  (hn, ht, hc, hg, ha, hb, hf, hd, hx, hy) = left
  (kn, kt, kc, kg, ka, kb, kf, kd, kx, ky) = right
  +l = S.lines(s, p)
  +r = S.lines(s, q)
  %integer(n, nn, 8n, hn, kn, H.field(l, r, 11n, 7n, same)) : {p == S.Terms{_, tt, cc, gg, aa, bb, ff, dd, xx, yy} : S.Terms}
  %integer(t, tt, 32n, ht, kt, H.field(l, r, 13n, 28n, same)) : {p == S.Terms{n, _, cc, gg, aa, bb, ff, dd, xx, yy} : S.Terms}
  %integer(c, cc, 32n, hc, kc, H.field(l, r, 14n, 19n, same)) : {p == S.Terms{n, t, _, gg, aa, bb, ff, dd, xx, yy} : S.Terms}
  %integer(g, gg, 8n, hg, kg, H.field(l, r, 12n, 11n, same)) : {p == S.Terms{n, t, c, _, aa, bb, ff, dd, xx, yy} : S.Terms}
  %H.same_address(a, aa, address(a, ha), address(aa, ka), H.field(l, r, 3n, 14n, same)) : {p == S.Terms{n, t, c, g, _, bb, ff, dd, xx, yy} : S.Terms}
  %H.same_address(b, bb, address(b, hb), address(bb, kb), H.field(l, r, 5n, 18n, same)) : {p == S.Terms{n, t, c, g, a, _, ff, dd, xx, yy} : S.Terms}
  %H.decimal(f, ff, hf, kf, H.field(l, r, 7n, 24n, same)) : {p == S.Terms{n, t, c, g, a, b, _, dd, xx, yy} : S.Terms}
  %H.decimal(d, dd, hd, kd, H.field(l, r, 9n, 25n, same)) : {p == S.Terms{n, t, c, g, a, b, f, _, xx, yy} : S.Terms}
  %H.decimal(x, xx, hx, kx, H.field(l, r, 4n, 26n, same)) : {p == S.Terms{n, t, c, g, a, b, f, d, _, yy} : S.Terms}
  %H.decimal(y, yy, hy, ky, H.field(l, r, 6n, 29n, same)) : {p == S.Terms{n, t, c, g, a, b, f, d, x, _} : S.Terms}
  {==}

def reviewed(a, b, s, x, y, f, g, left, right, same):
  l = accepted(a, s, x, f, Q.sound(a, s, x, f, left))
  r = accepted(b, s, y, g, Q.sound(b, s, y, g, right))
  Equal.cong(S.Terms, I.Octets, S.raw(s), x, y, visible(s, x, y, l, r, same))
