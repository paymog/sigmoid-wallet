import Base
import ./shape.bend as H
import ./build.bend as B
import ./token.bend as T
import ./octets-proof.bend as E
import ../amount-word.bend as W
import bend-kit-int@0.2.0.0/int.bend as Int

def index(c: H.Creation) -> Nat:
  Bool.pick(Nat, H.creates(c), 8n, 6n)

def size(c: H.Creation, b: H.Budget) -> Nat:
  Nat.add(index(c), Bool.pick(Nat, Nat.is_lt(0n, H.count(b)), 1n, 0n))

def wire(block: B.Bytes, units: B.Bytes, decimals: Nat, +c: H.Creation, +b: H.Budget) -> B.Bytes:
  H.token_tail(block, units, decimals, c, b, index(c), Nat.is_lt(0n, H.count(b)))

def exact(+xs: B.Bytes, block: B.Bytes, units: B.Bytes, decimals: Nat, +c: H.Creation, +b: H.Budget) -> Type:
  {H.suffix(xs, Some{size(c, b)}, List.length(&2, Nat, xs)) == Done{H.Fields{block, units, decimals, c, b}} : Result<&2, &2, String, H.Fields>}

def simple(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation) -> Type:
  exact(wire(block, units, decimals, c, H.Default{}), block, units, decimals, c, H.Default{})

def unpriced(+decimals: Nat, +block: B.Bytes, +units: B.Bytes, +c: H.Creation,
    a: simple(block, units, decimals, H.Existing{}),
    b: simple(block, units, decimals, H.Create{}),
    d: simple(block, units, decimals, H.Idempotent{})) ->
    simple(block, units, decimals, c):
  match c:
    case H.Existing{}: a
    case H.Create{}: b
    case H.Idempotent{}: d

def plain(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation,
    h: {List.length(&2, Nat, block) == 32n : Nat}, u: {List.length(&2, Nat, units) == 8n : Nat}) -> simple(block, units, decimals, c):
  E.fixed(32n, block, xs => simple(xs, units, decimals, c), h,
    +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 =>
    +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 =>
    +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 =>
    +x24 => +x25 => +x26 => +x27 => +x28 => +x29 => +x30 => +x31 =>
    E.fixed(8n, units, ys => simple([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31], ys, decimals, c), u,
      +a => +b => +d => +e => +f => +g => +i => +j => unpriced(decimals, [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31], [a,b,d,e,f,g,i,j], c, {==}, {==}, {==})))

def price_ix(price: Maybe<&2, B.Bytes>, i: Nat, rest: B.Bytes) -> B.Bytes:
  match price:
    case None{}: rest
    case Some{rate}: i <> 0n <> 9n <> 3n <> List.append(&2, Nat, rate, rest)

def number(price: Maybe<&2, B.Bytes>) -> Nat:
  match price:
    case None{}: 1n
    case Some{_}: 2n

def encoded(+c: H.Creation, block: B.Bytes, units: B.Bytes, decimals: Nat, limit: B.Bytes, +price: Maybe<&2, B.Bytes>) -> B.Bytes:
  +i = index(c)
  send : B.Bytes = 5n <> 4n <> 1n <> 3n <> 2n <> 0n <> 10n <> 12n <> List.append(&2, Nat, units, [decimals])
  rate = price_ix(price, i, H.creation(c, send))
  ix : B.Bytes = Nat.add(number(price), Bool.pick(Nat, H.creates(c), 2n, 1n)) <> i <> 0n <> 5n <> 2n <> List.append(&2, Nat, limit, rate)
  programs = Bool.pick(Unit -> B.Bytes, H.creates(c), _ => List.append(&2, Nat, List.replicate(Nat, 32n, 0n), H.associated()), _ => [])(Unit{})
  List.append(&2, Nat, T.program(), List.append(&2, Nat, List.append(&2, Nat, programs, H.compute()), List.append(&2, Nat, block, ix)))

def payload(+c: H.Creation, block: B.Bytes, units: B.Bytes, decimals: Nat, limit: B.Bytes, price: B.Bytes) -> B.Bytes:
  encoded(c, block, units, decimals, limit, Some{price})

def premium(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +limit: B.Bytes, +price: B.Bytes) -> Type:
  exact(payload(c, block, units, decimals, limit, price), block, units, decimals, c, H.Priced{W.from_le(4n, limit), W.from_le(8n, price)})

def paid(+decimals: Nat, +block: B.Bytes, +units: B.Bytes, +c: H.Creation, +limit: B.Bytes, +price: B.Bytes,
    a: premium(block, units, decimals, H.Existing{}, limit, price),
    b: premium(block, units, decimals, H.Create{}, limit, price),
    d: premium(block, units, decimals, H.Idempotent{}, limit, price)) ->
    premium(block, units, decimals, c, limit, price):
  match c:
    case H.Existing{}: a
    case H.Create{}: b
    case H.Idempotent{}: d


def priced(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +limit: B.Bytes, +price: B.Bytes,
    h: {List.length(&2, Nat, block) == 32n : Nat}, u: {List.length(&2, Nat, units) == 8n : Nat},
    l: {List.length(&2, Nat, limit) == 4n : Nat}, r: {List.length(&2, Nat, price) == 8n : Nat}) ->
    premium(block, units, decimals, c, limit, price):
  E.fixed(32n, block, xs => premium(xs, units, decimals, c, limit, price), h,
    +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 =>
    +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 =>
    +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 =>
    +x24 => +x25 => +x26 => +x27 => +x28 => +x29 => +x30 => +x31 => (
    +hash : B.Bytes = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31]
    E.fixed(8n, units, xs => premium(hash, xs, decimals, c, limit, price), u,
      +a => +b => +d => +e => +f => +g => +i => +j => (
      +le : B.Bytes = [a,b,d,e,f,g,i,j]
      E.fixed(4n, limit, xs => premium(hash, le, decimals, c, xs, price), l,
        +s => +t => +v => +w =>
        E.fixed(8n, price, xs => premium(hash, le, decimals, c, [s,t,v,w], xs), r,
          +y0 => +y1 => +y2 => +y3 => +y4 => +y5 => +y6 => +y7 =>
          paid(decimals, hash, le, c, [s,t,v,w], [y0,y1,y2,y3,y4,y5,y6,y7], {==}, {==}, {==})))))))

def computed(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +limit: B.Bytes, +price: B.Bytes,
    +value: Word(32n), +rate: Word(64n), h: {List.length(&2, Nat, block) == 32n : Nat}, u: {List.length(&2, Nat, units) == 8n : Nat},
    left: {List.length(&2, Nat, limit) == 4n : Nat} & {W.from_le(4n, limit) == value : Word(32n)},
    right: {List.length(&2, Nat, price) == 8n : Nat} & {W.from_le(8n, price) == rate : Word(64n)}) ->
    exact(payload(c, block, units, decimals, limit, price), block, units, decimals, c, H.Priced{value, rate}):
  (l, v) = left
  (r, p) = right
  +xs = payload(c, block, units, decimals, limit, price)
  %v : exact(xs, block, units, decimals, c, H.Priced{_, rate})
  %p : exact(xs, block, units, decimals, c, H.Priced{W.from_le(4n, limit), _})
  priced(block, units, decimals, c, limit, price, h, u, l, r)

def limited(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +limit: B.Bytes) -> Type:
  exact(encoded(c, block, units, decimals, limit, None{}), block, units, decimals, c, H.Limit{W.from_le(4n, limit)})

def limit_cases(+hash: B.Bytes, +le: B.Bytes, +n: Nat, +c: H.Creation, +limit: B.Bytes,
    a: limited(hash, le, n, H.Existing{}, limit), b: limited(hash, le, n, H.Create{}, limit), d: limited(hash, le, n, H.Idempotent{}, limit)) ->
    limited(hash, le, n, c, limit):
  match c:
    case H.Existing{}: a
    case H.Create{}: b
    case H.Idempotent{}: d

def limit_only(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +limit: B.Bytes, +value: Word(32n),
    h: {List.length(&2, Nat, block) == 32n : Nat}, u: {List.length(&2, Nat, units) == 8n : Nat},
    proof: {List.length(&2, Nat, limit) == 4n : Nat} & {W.from_le(4n, limit) == value : Word(32n)}) ->
    exact(encoded(c, block, units, decimals, limit, None{}), block, units, decimals, c, H.Limit{value}):
  (l, eq) = proof
  %eq : exact(encoded(c, block, units, decimals, limit, None{}), block, units, decimals, c, H.Limit{_})
  E.fixed(32n, block, xs => limited(xs, units, decimals, c, limit), h,
    +x0 => +x1 => +x2 => +x3 => +x4 => +x5 => +x6 => +x7 =>
    +x8 => +x9 => +x10 => +x11 => +x12 => +x13 => +x14 => +x15 =>
    +x16 => +x17 => +x18 => +x19 => +x20 => +x21 => +x22 => +x23 =>
    +x24 => +x25 => +x26 => +x27 => +x28 => +x29 => +x30 => +x31 => (
    +hash : B.Bytes = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31]
    E.fixed(8n, units, xs => limited(hash, xs, decimals, c, limit), u,
      +a => +b => +d => +e => +f => +g => +i => +j => (
      +le : B.Bytes = [a,b,d,e,f,g,i,j]
      E.fixed(4n, limit, xs => limited(hash, le, decimals, c, xs), l,
        +s => +t => +v => +w =>
        limit_cases(hash, le, decimals, c, [s,t,v,w], {==}, {==}, {==}))))))

def suffix(+block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +b: H.Budget,
    h: {List.length(&2, Nat, block) == 32n : Nat}, u: {List.length(&2, Nat, units) == 8n : Nat}) ->
    exact(wire(block, units, decimals, c, b), block, units, decimals, c, b):
  match b:
    case H.Default{}: plain(block, units, decimals, c, h, u)
    case H.Limit{+value}: limit_only(block, units, decimals, c, List.reverse(&2, Nat, W.octets(4n, value, [])), value, h, u, E.little_endian(4n, value))
    case H.Priced{+value, +rate}:
      computed(block, units, decimals, c, List.reverse(&2, Nat, W.octets(4n, value, [])), B.little(Int.U64{rate}),
        value, rate, h, u, E.little_endian(4n, value), E.little_endian(8n, rate))
