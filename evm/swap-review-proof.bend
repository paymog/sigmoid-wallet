import Base
import ./swap.bend as S
import ./swap-proof.bend as Q
import ./review-field.bend as F
import ./review-field-proof.bend as H
import ./intent.bend as I
import ./envelope.bend as C
import ./envelope-proof.bend as P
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

def shown(p: S.Terms) -> Type:
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  (H.yes(C.integer(n, 8n)) & H.yes(C.integer(t, 32n)) & H.yes(C.integer(c, 32n)) & H.yes(C.integer(g, 8n))) &
  H.yes(C.token(a)) & H.yes(C.token(b)) & H.yes(F.sized(f, 32n)) & H.yes(F.sized(d, 32n)) & H.yes(F.sized(x, 32n)) & H.yes(F.sized(y, 32n))

def combine(+s: I.Octets, +n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets, +a: I.Octets, +b: I.Octets,
    +f: I.Octets, +d: I.Octets, +x: I.Octets, +y: I.Octets, +h: H.yes(C.fees(n, t, c, g)), abi: Q.Abi(s, a, b, f, d, x, y)) ->
    shown(S.Terms{n, t, c, g, a, b, f, d, x, y}):
  (_, ta, tb, hf, hd, hx, hy) = abi
  (P.integers(n, t, c, g, h),   ta, tb, hf, hd, hx, hy)

def evidence(+s: I.Octets, +p: S.Terms, +ok: H.yes(S.valid(s, p))) -> shown(p):
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  +fees = C.fees(n, t, c, g)
  +call = C.pair(s, a, b) && S.amounts(f, d, x, y)
  combine(s, n, t, c, g, a, b, f, d, x, y, B.eq_true_of_and_left(fees, call, ok), Q.sizes(s, a, b, f, d, x, y, B.eq_true_of_and_right(fees, call, ok)))

def accepted(+raw: I.Octets, +s: I.Octets, +p: S.Terms, +fee: Word(256n),
    h: {raw == S.raw(s, p) : I.Octets} & H.yes(S.valid(s, p)) & {S.cost(p) == Some{fee} : Maybe<&2, Word(256n)>}) -> shown(p):
  (_, ok, _) = h
  evidence(s, p, ok)

def visible(+s: I.Octets, +p: S.Terms, +q: S.Terms, left: shown(p), right: shown(q), +same: {S.lines(s, p) == S.lines(s, q) : List<&2, String>}) -> {p == q : S.Terms}:
  S.Terms{n, t, c, g, a, b, f, d, x, y} = p
  S.Terms{nn, tt, cc, gg, aa, bb, ff, dd, xx, yy} = q
  ((hn, ht, hc, hg), ha, hb, hf, hd, hx, hy) = left
  ((kn, kt, kc, kg), ka, kb, kf, kd, kx, ky) = right
  +l = S.lines(s, p)
  +r = S.lines(s, q)
  %P.integer(n, nn, 8n, hn, kn, H.field(l, r, 11n, 7n, same)) : {p == S.Terms{_, tt, cc, gg, aa, bb, ff, dd, xx, yy} : S.Terms}
  %P.integer(t, tt, 32n, ht, kt, H.field(l, r, 13n, 28n, same)) : {p == S.Terms{n, _, cc, gg, aa, bb, ff, dd, xx, yy} : S.Terms}
  %P.integer(c, cc, 32n, hc, kc, H.field(l, r, 14n, 19n, same)) : {p == S.Terms{n, t, _, gg, aa, bb, ff, dd, xx, yy} : S.Terms}
  %P.integer(g, gg, 8n, hg, kg, H.field(l, r, 12n, 11n, same)) : {p == S.Terms{n, t, c, _, aa, bb, ff, dd, xx, yy} : S.Terms}
  %H.same_address(a, aa, P.address(a, ha), P.address(aa, ka), H.field(l, r, 3n, 14n, same)) : {p == S.Terms{n, t, c, g, _, bb, ff, dd, xx, yy} : S.Terms}
  %H.same_address(b, bb, P.address(b, hb), P.address(bb, kb), H.field(l, r, 5n, 18n, same)) : {p == S.Terms{n, t, c, g, a, _, ff, dd, xx, yy} : S.Terms}
  %H.decimal(f, ff, hf, kf, H.field(l, r, 7n, 24n, same)) : {p == S.Terms{n, t, c, g, a, b, _, dd, xx, yy} : S.Terms}
  %H.decimal(d, dd, hd, kd, H.field(l, r, 9n, 25n, same)) : {p == S.Terms{n, t, c, g, a, b, f, _, xx, yy} : S.Terms}
  %H.decimal(x, xx, hx, kx, H.field(l, r, 4n, 26n, same)) : {p == S.Terms{n, t, c, g, a, b, f, d, _, yy} : S.Terms}
  %H.decimal(y, yy, hy, ky, H.field(l, r, 6n, 29n, same)) : {p == S.Terms{n, t, c, g, a, b, f, d, x, _} : S.Terms}
  {==}

def reviewed(a, b, s, x, y, f, g, left, right, same):
  l = accepted(a, s, x, f, Q.sound(a, s, x, f, left))
  r = accepted(b, s, y, g, Q.sound(b, s, y, g, right))
  Equal.cong(S.Terms, I.Octets, S.raw(s), x, y, visible(s, x, y, l, r, same))
