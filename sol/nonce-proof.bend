import Base
import ./nonce.bend as N
import ./message.bend as M
import ./account-proof.bend as A
import ./instruction-proof.bend as I
import ./native-accounts-proof.bend as K
import ../decoding.bend as D

def encode(a: D.Octets, v: D.Octets, f: D.Octets) -> D.Octets:
  1n <> 0n <> 0n <> 0n <> 1n <> 0n <> 0n <> 0n <> List.append(&2, Nat, a, List.append(&2, Nat, v, f))

def widths(+a: D.Octets, +v: D.Octets, +f: D.Octets) -> Type:
  {List.length(&2, Nat, a) == 32n : Nat} & {List.length(&2, Nat, v) == 32n : Nat} & {List.length(&2, Nat, f) == 8n : Nat}

# A short authority and a long value can still total 80 bytes.
law roundtrip:
  for +a: D.Octets
  for +v: D.Octets
  for +f: D.Octets
  for size: widths(a, v, f)
  {N.decode(encode(a, v, f)) == Some{N.Account{a, v, f}} : Maybe<&2, N.Account>}

def exact(-xs: D.Octets, out: Maybe<&2, N.Account>) -> Type:
  match out:
    case None{}: Unit
    case Some{N.Account{a, v, f}}: widths(a, v, f) & {xs == encode(a, v, f) : D.Octets}

# Legacy and trailing bytes can leave all three payload fields intact.
law canonical:
  for +xs: D.Octets
  exact(xs, N.decode(xs))

def roundtrip(a, v, f, size):
  (sa, (sv, sf)) = size
  +tail = List.append(&2, Nat, v, f)
  %Equal.sym(N.Span, M.window(32n, List.append(&2, Nat, a, tail)), Done{M.Span{a, tail}}, K.read32(a, tail, sa)) : {N.authority(_) == Some{N.Account{a, v, f}} : Maybe<&2, N.Account>}
  %Equal.sym(N.Span, M.window(32n, tail), Done{M.Span{v, f}}, K.read32(v, f, sv)) : {N.value(a, _) == Some{N.Account{a, v, f}} : Maybe<&2, N.Account>}
  %Equal.sym(Nat, List.length(&2, Nat, f), 8n, sf) : {Bool.pick(Maybe<&2, N.Account>, Nat.is_eq(_, 8n), Some{N.Account{a, v, f}}, None{}) == Some{N.Account{a, v, f}} : Maybe<&2, N.Account>}
  {==}

def fee(+xs: D.Octets, +a: D.Octets, +v: D.Octets, +f: D.Octets, ok: Bool,
    sa: {List.length(&2, Nat, a) == 32n : Nat}, sv: {List.length(&2, Nat, v) == 32n : Nat},
    sf: {Nat.is_eq(List.length(&2, Nat, f), 8n) == ok : Bool}, eq: {xs == encode(a, v, f) : D.Octets}) ->
    exact(xs, Bool.pick(Maybe<&2, N.Account>, ok, Some{N.Account{a, v, f}}, None{})):
  match ok:
    case False{}: Unit{}
    case True{}: ((sa, (sv, I.nat.equal(List.length(&2, Nat, f), 8n, sf))), eq)

def value(+xs: D.Octets, +a: D.Octets, +tail: D.Octets, +r: N.Span, part: A.window(32n, tail, r),
    sa: {List.length(&2, Nat, a) == 32n : Nat}, eq: {xs == encode(a, [], tail) : D.Octets}) -> exact(xs, N.value(a, r)):
  match r:
    case Fail{_}: Unit{}
    case Done{M.Span{v, f}}:
      (sv, join) = part
      fee(xs, a, v, f, Nat.is_eq(List.length(&2, Nat, f), 8n), sa, sv, {==},
        (%join : {xs == encode(a, [], _) : D.Octets}; eq))

def authority(+xs: D.Octets, +rest: D.Octets, +r: N.Span, part: A.window(32n, rest, r),
    eq: {xs == encode([], [], rest) : D.Octets}) -> exact(xs, N.authority(r)):
  match r:
    case Fail{_}: Unit{}
    case Done{M.Span{a, tail}}:
      (sa, join) = part
      value(xs, a, tail, M.window(32n, tail), A.window.exact(32n, tail), sa,
        (%join : {xs == encode([], [], _) : D.Octets}; eq))

def body(+xs: D.Octets, +h: D.Octets, +rest: D.Octets, ok: Bool, same: {M.same(h, N.header()) == ok : Bool},
    eq: {xs == List.append(&2, Nat, h, rest) : D.Octets}) -> exact(xs, N.body(ok, rest)):
  match ok:
    case False{}: Unit{}
    case True{}:
      authority(xs, rest, M.window(32n, rest), A.window.exact(32n, rest),
        (%I.lists.equal(h, N.header(), same) : {xs == List.append(&2, Nat, _, rest) : D.Octets}; eq))

def version(+xs: D.Octets, +r: N.Span, part: A.window(8n, xs, r)) -> exact(xs, N.version(r)):
  match r:
    case Fail{_}: Unit{}
    case Done{M.Span{h, rest}}:
      (_, eq) = part
      body(xs, h, rest, M.same(h, N.header()), {==}, eq)

def canonical(xs):
  version(xs, M.window(8n, xs), A.window.exact(8n, xs))
