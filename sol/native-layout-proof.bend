import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./token.bend as T
import ./octets-proof.bend as E
import ./shape.bend as H
import ./build.bend as B
import ./message.bend as M
import ./returned-proof.bend as R
import ./native-accounts-proof.bend as K
import ../amount-word.bend as W
import bend-kit-int@0.2.0.0/int.bend as Int

import ./native-instructions-proof.bend as J

def ro(b: H.Budget) -> Nat: Bool.pick(Nat, Nat.is_lt(0n, H.count(b)), 2n, 1n)

def extra(b: H.Budget) -> B.Keys: Bool.pick(B.Keys, Nat.is_lt(0n, H.count(b)), [H.compute()], [])

def suffix(b: H.Budget, block: B.Bytes) -> B.Bytes:
  programs = List.append(&2, Nat, J.sys(), Bool.pick(Unit -> B.Bytes, Nat.is_lt(0n, H.count(b)), _ => H.compute(), _ => [])(Unit{}))
  List.append(&2, Nat, programs, block)

def layout(+payer: B.Bytes, +keys: B.Keys, +rows: B.Rows, block: B.Bytes, +b: H.Budget) -> H.Native:
  +i : Nat = 1n+List.length(&2, B.Bytes, keys)
  H.Layout{False{}, ro(b), 1n+K.count(keys, ro(b)), B.accounts(payer <> keys, suffix(b, block)), 1n+i, b,
    List.length(&2, M.Transfer, rows), B.transfers(rows, keys, i, [])}

def header(+keys: B.Keys, +b: H.Budget) -> Data:
  +n : Nat = 1n+K.count(keys, ro(b))
  {Bool.and(Nat.is_lt(0n, ro(b)), Bool.and(Nat.is_lt(ro(b), n), Nat.is_lt(n, 128n))) == True{} : Bool}

def valid(+rows: B.Rows) -> Data:
  +n = List.length(&2, M.Transfer, rows)
  {Bool.and(Nat.is_lt(0n, n), Nat.is_lt(n, 128n)) == True{} : Bool}

def unique(payer: B.Bytes, keys: B.Keys, b: H.Budget) -> Type:
  K.unique(keys, [payer], J.sys() <> extra(b))

def last(+b: H.Budget, +block: B.Bytes, +ix: B.Bytes, +seen: B.Keys, ok: K.end(J.sys() <> extra(b), seen)) ->
    {M.accounts(ro(b), List.append(&2, Nat, suffix(b, block), ix), seen) == Done{M.Accounts{J.sys() <> extra(b), List.append(&2, Nat, block, ix)}} : Result<&2, &2, String, M.Accounts>}:
  match b:
    case H.Default{}:
      (size, (fresh, _)) = ok
      +body = List.append(&2, Nat, block, ix)
      K.one(0n, J.sys(), body, seen, [], body, size, fresh, {==})
    case H.Limit{_}:
      (size, (fresh, (c, (different, _)))) = ok
      +body = List.append(&2, Nat, block, ix)
      K.one(1n, J.sys(), List.append(&2, Nat, H.compute(), body), seen, [H.compute()], body, size, fresh,
        K.one(0n, H.compute(), body, J.sys() <> seen, [], body, c, different, {==}))
    case H.Priced{_, _}:
      (size, (fresh, (c, (different, _)))) = ok
      +body = List.append(&2, Nat, block, ix)
      K.one(1n, J.sys(), List.append(&2, Nat, H.compute(), body), seen, [H.compute()], body, size, fresh,
        K.one(0n, H.compute(), body, J.sys() <> seen, [], body, c, different, {==}))

def width(+b: H.Budget, +block: B.Bytes, h: {List.length(&2, Nat, block) == 32n : Nat}) ->
    {List.length(&2, Nat, suffix(b, block)) == Nat.mul(1n+ro(b), 32n) : Nat}:
  match b:
    case H.Default{}: K.width(J.sys(), block, 32n, {==}, h)
    case H.Limit{_}: K.width(J.sys(), List.append(&2, Nat, H.compute(), block), 64n, {==}, K.width(H.compute(), block, 32n, {==}, h))
    case H.Priced{_, _}: K.width(J.sys(), List.append(&2, Nat, H.compute(), block), 64n, {==}, K.width(H.compute(), block, 32n, {==}, h))

def parsed(+payer: B.Bytes, +keys: B.Keys, +rows: B.Rows, +block: B.Bytes, +b: H.Budget,
    +p: {List.length(&2, Nat, payer) == 32n : Nat}, +sizes: K.sized(keys), +h: {List.length(&2, Nat, block) == 32n : Nat},
    ok: unique(payer, keys, b), bounds: header(keys, b), count: valid(rows), exact: J.exact(rows, keys, payer, extra(b))) ->
    {M.parse(H.plain(layout(payer, keys, rows, block, b)), payer) == Done{rows} : Result<&2, &2, String, B.Rows>}:
  +ix : B.Bytes = List.length(&2, M.Transfer, rows) <> B.transfers(rows, keys, 1n+List.length(&2, B.Bytes, keys), [])
  K.frame(payer, keys, J.sys() <> extra(b), ro(b), suffix(b, block), block, ix, rows, p, bounds,
    K.bytes(payer <> keys, suffix(b, block), ro(b), (p, sizes), width(b, block, h)),
    K.read(keys, [payer], J.sys() <> extra(b), ro(b), suffix(b, block), block, ix, sizes, ok, +s => u => last(b, block, ix, s, u)),
    K.body(payer, keys, extra(b), block, rows, ro(b), h, count, exact))

def block_at(+b: H.Budget, +block: B.Bytes, +ix: B.Bytes, h: {List.length(&2, Nat, block) == 32n : Nat}) ->
    {T.key(List.append(&2, Nat, suffix(b, block), ix), Nat.mul(ro(b), 32n)) == block : B.Bytes}:
  match b:
    case H.Default{}: E.first(block, ix, h)
    case H.Limit{_}: E.first(block, ix, h)
    case H.Priced{_, _}: E.first(block, ix, h)

def recent(+payer: B.Bytes, +keys: B.Keys, +rows: B.Rows, +block: B.Bytes, +b: H.Budget,
    p: {List.length(&2, Nat, payer) == 32n : Nat}, sizes: K.sized(keys), h: {List.length(&2, Nat, block) == 32n : Nat}) ->
    {H.block(H.extended(layout(payer, keys, rows, block, b))) == block : B.Bytes}:
  +i : Nat = 1n+List.length(&2, B.Bytes, keys)
  +ix : B.Bytes = Nat.add(H.count(b), List.length(&2, M.Transfer, rows)) <> H.instructions(b, 1n+i, B.transfers(rows, keys, i, []))
  Equal.trans(B.Bytes, H.block(H.extended(layout(payer, keys, rows, block, b))), T.key(List.append(&2, Nat, suffix(b, block), ix), Nat.mul(ro(b), 32n)), block,
    K.skip(payer <> keys, suffix(b, block), ix, ro(b), (p, sizes)), block_at(b, block, ix, h))

def compute_key(+keys: B.Keys, +block: B.Bytes, sizes: K.sized(keys)) ->
    {T.key(B.accounts(keys, List.append(&2, Nat, J.sys(), List.append(&2, Nat, H.compute(), block))), Nat.mul(1n+List.length(&2, B.Bytes, keys), 32n)) == H.compute() : B.Bytes}:
  match keys:
    case Nil{}: E.first(H.compute(), block, {==})
    case +key <> +tail:
      (width, next) = sizes
      +data = B.accounts(tail, List.append(&2, Nat, J.sys(), List.append(&2, Nat, H.compute(), block)))
      +offset = Nat.mul(1n+List.length(&2, B.Bytes, tail), 32n)
      Equal.trans(B.Bytes, T.key(List.append(&2, Nat, key, data), 32n+offset), T.key(data, offset), H.compute(), E.key(key, data, offset, width), compute_key(tail, block, next))

def readonly(+i: Nat) -> {Bool.and(Nat.is_le(Nat.sub(Nat.add(i, 2n), 2n), 1n+i), Nat.is_lt(1n+i, Nat.add(i, 2n))) == True{} : Bool}:
  %Equal.sym(Nat, Nat.sub(Nat.add(i, 2n), 2n), i, K.writable(2n, i)) : {Bool.and(Nat.is_le(_, 1n+i), Nat.is_lt(1n+i, Nat.add(i, 2n))) == True{} : Bool}
  %N.add_comm(2n, i) : {Bool.and(Nat.is_le(i, 1n+i), Nat.is_lt(1n+i, _)) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_lt(i, 1n+i), True{}, N.lt_succ_self(i)) : {Bool.and(Nat.is_le(i, 1n+i), _) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(i, 1n+i), True{}, (%N.add_comm(i, 1n) : {Nat.is_le(i, _) == True{} : Bool}; N.le_add_right(i, 1n))) : {Bool.and(_, True{}) == True{} : Bool}
  {==}

def program(+i: Nat, +data: B.Bytes, size: {List.length(&2, Nat, data) == Nat.mul(32n, 1n+Nat.add(i, 2n)) : Nat},
    compute: {T.key(data, Nat.mul(1n+i, 32n)) == H.compute() : B.Bytes}) ->
    {H.program(2n, Nat.add(i, 2n), data, 1n+i) == True{} : Bool}:
  +n = Nat.add(i, 2n)
  +len = Nat.mul(32n, 1n+n)
  +test = Nat.is_le(Nat.sub(n, 2n), 1n+i) && Nat.is_lt(1n+i, n)
  %Equal.sym(B.Bytes, T.key(data, Nat.mul(1n+i, 32n)), H.compute(), compute) :
    {(Nat.is_eq(List.length(&2, Nat, data), len) && Nat.is_le(Nat.sub(n, 2n), 1n+i) && Nat.is_lt(1n+i, n) && M.same(_, H.compute())) == True{} : Bool}
  %Equal.sym(Nat, List.length(&2, Nat, data), len, size) :
    {(Nat.is_eq(_, len) && Nat.is_le(Nat.sub(n, 2n), 1n+i) && Nat.is_lt(1n+i, n) && M.same(H.compute(), H.compute())) == True{} : Bool}
  %N.is_eq_refl_sym(len) : {(_ && Nat.is_le(Nat.sub(n, 2n), 1n+i) && Nat.is_lt(1n+i, n) && M.same(H.compute(), H.compute())) == True{} : Bool}
  %Equal.sym(Bool, test, True{}, readonly(i)) : {Bool.and(_, M.same(H.compute(), H.compute())) == True{} : Bool}
  R.refl(H.compute())

def priced(+n: Nat, +pid: Nat, +first: Nat, +more: Nat, +data: B.Bytes, +limit: B.Bytes, +price: B.Bytes, +tail: B.Bytes) -> Type:
  +ix = List.append(&2, Nat, limit, pid <> 0n <> 9n <> 3n <> List.append(&2, Nat, price, first <> tail))
  {H.layout.body(False{}, 2n, n, data, (3n+more) <> pid <> 0n <> 5n <> 2n <> ix) ==
   Some{H.Layout{False{}, 2n, n, data, pid, H.Priced{W.from_le(4n, limit), W.from_le(8n, price)}, 1n+more, first <> tail}} : Maybe<&2, H.Native>}

def unpack(+n: Nat, +pid: Nat, +first: Nat, +more: Nat, +data: B.Bytes, +limit: B.Bytes, +price: B.Bytes, +tail: B.Bytes, fits: {Nat.is_lt(3n+more, 128n) == True{} : Bool}, l: {List.length(&2, Nat, limit) == 4n : Nat}, p: {List.length(&2, Nat, price) == 8n : Nat}) ->
    priced(n, pid, first, more, data, limit, price, tail):
  E.fixed(4n, limit, xs => priced(n, pid, first, more, data, xs, price, tail), l, +a => +b => +c => +d =>
    E.fixed(8n, price, xs => priced(n, pid, first, more, data, [a,b,c,d], xs, tail), p, +e => +f => +g => +h => +i => +j => +k => +m =>
      (%Equal.sym(Bool, Nat.is_lt(3n+more, 128n), True{}, fits) :
        {Bool.pick(Unit -> Maybe<&2, H.Native>, _, _ => Some{H.Layout{False{}, 2n, n, data, pid, H.Priced{W.from_le(4n, [a,b,c,d]), W.from_le(8n, [e,f,g,h,i,j,k,m])}, 1n+more, first <> tail}}, _ => None{})(Unit{}) ==
        Some{H.Layout{False{}, 2n, n, data, pid, H.Priced{W.from_le(4n, [a,b,c,d]), W.from_le(8n, [e,f,g,h,i,j,k,m])}, 1n+more, first <> tail}} : Maybe<&2, H.Native>}; {==})))

def restore(+n: Nat, +pid: Nat, +first: Nat, +more: Nat, +data: B.Bytes, +units: Word(32n), +rate: Word(64n), +limit: B.Bytes, +price: B.Bytes, +tail: B.Bytes, fits: {Nat.is_lt(3n+more, 128n) == True{} : Bool},
    left: {List.length(&2, Nat, limit) == 4n : Nat} & {W.from_le(4n, limit) == units : Word(32n)},
    right: {List.length(&2, Nat, price) == 8n : Nat} & {W.from_le(8n, price) == rate : Word(64n)}) ->
    {H.layout.body(False{}, 2n, n, data, (3n+more) <> pid <> 0n <> 5n <> 2n <> List.append(&2, Nat, limit, pid <> 0n <> 9n <> 3n <> List.append(&2, Nat, price, first <> tail))) ==
     Some{H.Layout{False{}, 2n, n, data, pid, H.Priced{units, rate}, 1n+more, first <> tail}} : Maybe<&2, H.Native>}:
  (l, u) = left
  (p, r) = right
  +ix = List.append(&2, Nat, limit, pid <> 0n <> 9n <> 3n <> List.append(&2, Nat, price, first <> tail))
  %u : {H.layout.body(False{}, 2n, n, data, (3n+more) <> pid <> 0n <> 5n <> 2n <> ix) == Some{H.Layout{False{}, 2n, n, data, pid, H.Priced{_, rate}, 1n+more, first <> tail}} : Maybe<&2, H.Native>}
  %r : {H.layout.body(False{}, 2n, n, data, (3n+more) <> pid <> 0n <> 5n <> 2n <> ix) == Some{H.Layout{False{}, 2n, n, data, pid, H.Priced{W.from_le(4n, limit), _}, 1n+more, first <> tail}} : Maybe<&2, H.Native>}
  unpack(n, pid, first, more, data, limit, price, tail, fits, l, p)

def route(+b: H.Budget, +x: H.Native, msg: B.Bytes) -> Type:
  match x:
    case H.Layout{_, ro, n, data, i, _, _, _}:
      ({H.layout(msg) == None{} : Maybe<&2, H.Native>} & {b == H.Default{} : H.Budget}) |
      ({H.layout(msg) == Some{x} : Maybe<&2, H.Native>} & {H.program(ro, n, data, i) == True{} : Bool})

def limited(+n: Nat, +pid: Nat, +first: Nat, +more: Nat, +data: B.Bytes, +raw: B.Bytes, +tail: B.Bytes, +units: Word(32n)) -> Type:
  {H.layout.body(False{}, 2n, n, data, (2n+more) <> pid <> 0n <> 5n <> 2n <> List.append(&2, Nat, raw, first <> tail)) ==
    Some{H.Layout{False{}, 2n, n, data, pid, H.Limit{units}, 1n+more, first <> tail}} : Maybe<&2, H.Native>}

def limit(+n: Nat, +pid: Nat, +first: Nat, +more: Nat, +data: B.Bytes, +units: Word(32n), +raw: B.Bytes, +tail: B.Bytes,
    fits: {Nat.is_lt(2n+more, 128n) == True{} : Bool}, proof: {List.length(&2, Nat, raw) == 4n : Nat} & {W.from_le(4n, raw) == units : Word(32n)}) ->
    limited(n, pid, first, more, data, raw, 2n <> tail, units):
  (size, eq) = proof
  %eq : limited(n, pid, first, more, data, raw, 2n <> tail, _)
  E.fixed(4n, raw, xs => limited(n, pid, first, more, data, xs, 2n <> tail, W.from_le(4n, xs)), size, +a => +b => +c => +d =>
    (%Equal.sym(Bool, Nat.is_lt(2n+more, 128n), True{}, fits) :
      {Bool.pick(Unit -> Maybe<&2, H.Native>, _, _ => Some{H.Layout{False{}, 2n, n, data, pid, H.Limit{W.from_le(4n, [a,b,c,d])}, 1n+more, first <> 2n <> tail}}, _ => None{})(Unit{}) ==
       Some{H.Layout{False{}, 2n, n, data, pid, H.Limit{W.from_le(4n, [a,b,c,d])}, 1n+more, first <> 2n <> tail}} : Maybe<&2, H.Native>}; {==}))

def prefix(+payer: B.Bytes, +keys: B.Keys, +dest: B.Bytes, +le: B.Bytes, +rest: B.Rows, +block: B.Bytes, +b: H.Budget,
    +p: {List.length(&2, Nat, payer) == 32n : Nat}, +sizes: K.sized(keys), h: {List.length(&2, Nat, block) == 32n : Nat},
    count: {Nat.is_lt(Nat.add(H.count(b), 1n+List.length(&2, M.Transfer, rest)), 128n) == True{} : Bool}) ->
    route(b, layout(payer, keys, M.Transfer{dest, le} <> rest, block, b), H.extended(layout(payer, keys, M.Transfer{dest, le} <> rest, block, b))):
  match b:
    case H.Limit{+units}:
      +bgt : H.Budget = H.Limit{units}
      +data = B.accounts(payer <> keys, suffix(bgt, block))
      +rows : B.Rows = M.Transfer{dest, le} <> rest
      +n : Nat = 1n+K.count(keys, 2n)
      +i : Nat = 1n+List.length(&2, B.Bytes, keys)
      +k = List.length(&2, M.Transfer, rest)
      +tail = B.transfers(rows, keys, i, [])
      +body : B.Bytes = (2n+k) <> H.instructions(bgt, 1n+i, tail)
      +size = K.bytes(payer <> keys, suffix(bgt, block), 2n, (p, sizes), width(bgt, block, h))
      +x = layout(payer, keys, rows, block, bgt)
      Inr{(Equal.trans(Maybe<&2, H.Native>, H.layout(H.extended(x)), H.layout.body(False{}, 2n, n, data, body), Some{x}, K.split(2n, n, data, body, size),
        limit(n, 1n+i, i, k, data, units, List.reverse(&2, Nat, W.octets(4n, units, [])), List.drop(&2, Nat, tail, 2n), count,
          E.little_endian(4n, units))), program(i, data, size, compute_key(payer <> keys, block, (p, sizes))))}
    case H.Default{}:
      +data = B.accounts(payer <> keys, suffix(H.Default{}, block))
      +rows : B.Rows = M.Transfer{dest, le} <> rest
      +body : B.Bytes = List.length(&2, M.Transfer, rows) <> B.transfers(rows, keys, 1n+List.length(&2, B.Bytes, keys), [])
      size = K.bytes(payer <> keys, suffix(H.Default{}, block), 1n, (p, sizes), width(H.Default{}, block, h))
      Inl{(K.split(1n, 1n+K.count(keys, 1n), data, body, size), {==})}
    case H.Priced{+limit, +price}:
      +bgt : H.Budget = H.Priced{limit, price}
      +data = B.accounts(payer <> keys, suffix(bgt, block))
      +rows : B.Rows = M.Transfer{dest, le} <> rest
      +n : Nat = 1n+K.count(keys, 2n)
      +i : Nat = 1n+List.length(&2, B.Bytes, keys)
      +k = List.length(&2, M.Transfer, rest)
      +tail = B.transfers(rows, keys, i, [])
      +body : B.Bytes = (3n+k) <> H.instructions(bgt, 1n+i, tail)
      +size = K.bytes(payer <> keys, suffix(bgt, block), 2n, (p, sizes), width(bgt, block, h))
      +x = layout(payer, keys, rows, block, bgt)
      Inr{(Equal.trans(Maybe<&2, H.Native>, H.layout(H.extended(x)), H.layout.body(False{}, 2n, n, data, body), Some{x}, K.split(2n, n, data, body, size),
        restore(n, 1n+i, i, k, data, limit, price, List.reverse(&2, Nat, W.octets(4n, limit, [])), B.little(Int.U64{price}), List.drop(&2, Nat, tail, 1n), count,
          E.little_endian(4n, limit), E.little_endian(8n, price))), program(i, data, size, compute_key(payer <> keys, block, (p, sizes))))}
