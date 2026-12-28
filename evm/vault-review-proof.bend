import Base
import ./vault.bend as V
import ./envelope.bend as E
import ./envelope-proof.bend as L
import ./intent.bend as I
import ./review-field.bend as F
import ./review-field-proof.bend as H
import ./vault-proof.bend as Q

# The asset is not in the call. Equal reviews must also identify the same asset.
law reviewed:
  for +b: I.Octets
  for +d: I.Octets
  for +i: I.Network
  for +j: I.Network
  for +s: I.Octets
  for +v: I.Octets
  for +w: I.Octets
  for +a: I.Octets
  for +z: I.Octets
  for +x: V.Terms
  for +y: V.Terms
  for +f: Word(256n)
  for +g: Word(256n)
  for left: {V.decide(b, i, s, v, a) == Some{V.Request{x, f}} : V.Decision}
  for right: {V.decide(d, j, s, w, z) == Some{V.Request{y, g}} : V.Decision}
  for same: {V.lines(i, s, v, a, x) == V.lines(j, s, w, z, y) : List<&2, String>}
  {V.raw(i, s, v, x) == V.raw(j, s, w, y) : I.Octets} & {a == z : I.Octets}

def profile(m: Maybe<&2, I.Network>) -> I.Network:
  match m:
    case None{}: I.Ethereum{}
    case Some{i}: i

def network(+i: I.Network) -> {profile(I.lookup(I.profile(i))) == i : I.Network}:
  match i:
    case I.Ethereum{}: {==}
    case I.Sepolia{}: {==}
    case I.HyperEVM{}: {==}
    case I.HyperEVMMainnet{}: {==}
    case I.BaseMainnet{}: {==}
    case I.BaseSepolia{}: {==}

def network_eq(+i: I.Network, +j: I.Network, eq: {I.profile(i) == I.profile(j) : String}) -> {i == j : I.Network}:
  %network(i) : {_ == j : I.Network}
  %network(j) : {profile(I.lookup(I.profile(i))) == _ : I.Network}
  Equal.cong(String, I.Network, s => profile(I.lookup(s)), I.profile(i), I.profile(j), eq)

def action(+r: Bool) -> {String.eq(Bool.pick(String, r, "Redeem vault shares", "Deposit assets"), "Redeem vault shares") == r : Bool}:
  match r:
    case True{}: {==}
    case False{}: {==}

def action_eq(+r: Bool, +u: Bool, eq: {Bool.pick(String, r, "Redeem vault shares", "Deposit assets") == Bool.pick(String, u, "Redeem vault shares", "Deposit assets") : String}) -> {r == u : Bool}:
  %action(r) : {_ == u : Bool}
  %action(u) : {String.eq(Bool.pick(String, r, "Redeem vault shares", "Deposit assets"), "Redeem vault shares") == _ : Bool}
  %eq : {String.eq(Bool.pick(String, r, "Redeem vault shares", "Deposit assets"), "Redeem vault shares") == String.eq(_, "Redeem vault shares") : Bool}
  {==}

def shown(v: I.Octets, a: I.Octets, p: V.Terms) -> Type:
  V.Terms{n, t, c, g, _, x} = p
  (H.yes(E.integer(n, 8n)) & H.yes(E.integer(t, 32n)) & H.yes(E.integer(c, 32n)) & H.yes(E.integer(g, 8n))) &
  H.yes(E.token(v)) & H.yes(E.token(a)) & H.yes(F.sized(x, 32n))

def combine(+v: I.Octets, +a: I.Octets, +n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets, +r: Bool, +x: I.Octets,
    h: H.yes(E.fees(n, t, c, g)) & H.yes(E.token(v)) & H.yes(E.token(a)) & H.yes(F.sized(x, 32n))) -> shown(v, a, V.Terms{n, t, c, g, r, x}):
  (fees, rest) = h
  (L.integers(n, t, c, g, fees), rest)

def accepted(+b: I.Octets, +i: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +p: V.Terms, +f: Word(256n),
    h: {b == V.raw(i, s, v, p) : I.Octets} & H.yes(V.valid(s, v, a, p)) & {V.cost(p) == Some{f} : Maybe<&2, Word(256n)>}) -> shown(v, a, p):
  V.Terms{n, t, c, g, r, x} = p
  (_, ok, _) = h
  combine(v, a, n, t, c, g, r, x, Q.shown(s, v, a, n, t, c, g, r, x, ok))

def visible(+i: I.Network, +j: I.Network, +s: I.Octets, +v: I.Octets, +w: I.Octets, +a: I.Octets, +z: I.Octets, +p: V.Terms, +q: V.Terms,
    left: shown(v, a, p), right: shown(w, z, q), +same: {V.lines(i, s, v, a, p) == V.lines(j, s, w, z, q) : List<&2, String>}) ->
    {V.raw(i, s, v, p) == V.raw(j, s, w, q) : I.Octets} & {a == z : I.Octets}:
  V.Terms{n, t, c, g, r, x} = p
  V.Terms{nn, tt, cc, gg, u, y} = q
  ((hn, ht, hc, hg), hv, ha, hx) = left
  ((kn, kt, kc, kg), hw, hz, hy) = right
  +l = V.lines(i, s, v, a, p)
  +m = V.lines(j, s, w, z, q)
  asset = H.same_address(a, z, L.address(a, ha), L.address(z, hz), H.field(l, m, 3n, 22n, same))
  eq : {p == q : V.Terms} = (
    %L.integer(n, nn, 8n, hn, kn, H.field(l, m, 8n, 7n, same)) : {p == V.Terms{_, tt, cc, gg, u, y} : V.Terms}
    %L.integer(t, tt, 32n, ht, kt, H.field(l, m, 10n, 28n, same)) : {p == V.Terms{n, _, cc, gg, u, y} : V.Terms}
    %L.integer(c, cc, 32n, hc, kc, H.field(l, m, 11n, 19n, same)) : {p == V.Terms{n, t, _, gg, u, y} : V.Terms}
    %L.integer(g, gg, 8n, hg, kg, H.field(l, m, 9n, 11n, same)) : {p == V.Terms{n, t, c, _, u, y} : V.Terms}
    %action_eq(r, u, H.field(l, m, 0n, 8n, same)) : {p == V.Terms{n, t, c, g, _, y} : V.Terms}
    %H.decimal(x, y, hx, hy, H.field(l, m, 4n, 26n, same)) : {p == V.Terms{n, t, c, g, r, _} : V.Terms}
    {==})
  %network_eq(i, j, H.field(l, m, 1n, 9n, same)) : {V.raw(i, s, v, p) == V.raw(_, s, w, q) : I.Octets} & {a == z : I.Octets}
  %H.same_address(v, w, L.address(v, hv), L.address(w, hw), H.field(l, m, 2n, 9n, same)) : {V.raw(i, s, v, p) == V.raw(i, s, _, q) : I.Octets} & {a == z : I.Octets}
  (Equal.cong(V.Terms, I.Octets, V.raw(i, s, v), p, q, eq), asset)

def reviewed(b, d, i, j, s, v, w, a, z, x, y, f, g, left, right, same):
  l = accepted(b, i, s, v, a, x, f, Q.sound(b, i, s, v, a, x, f, left))
  r = accepted(d, j, s, w, z, y, g, Q.sound(d, j, s, w, z, y, g, right))
  visible(i, j, s, v, w, a, z, x, y, l, r, same)
