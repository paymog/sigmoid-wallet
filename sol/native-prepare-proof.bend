import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./intent.bend as I
import ./token.bend as T
import ./octets-proof.bend as E
import ../amount-word.bend as W
import ./shape.bend as H
import ./build.bend as B
import ./policy.bend as P
import ./message.bend as M
import ./address.bend as A
import ./returned-proof.bend as R
import ./PROOF.bend as Z
import ./invoice-proof.bend as Fee
import bend-kit-int@0.2.0.0/int.bend as Int

def native(+net: String, payer: B.Bytes, dest: B.Bytes, units: B.Bytes, lines: List<&2, String>, fees: H.Fees, result: P.Decision) -> Type:
  Fee.accepts(net, cost => P.native(net, M.address(payer), [M.Transfer{dest, units}], cost), P.NativeLines{lines}, result, Some{fees})

def parse(+net: String, +payer: B.Bytes, +dest: B.Bytes, +units: B.Bytes, +b: H.Budget, +fees: H.Fees, +msg: B.Bytes, +body: B.Bytes,
    +signer: String, +recipient: String, pa: {A.render(payer) == Some{signer} : Maybe<&2, String>}, da: {A.render(dest) == Some{recipient} : Maybe<&2, String>},
    rows: {M.parse(body, payer) == Done{[M.Transfer{dest, units}]} : Result<&2, &2, String, List<&2, M.Transfer>>},
    paid: {H.fees(H.Existing{}, b) == Some{fees} : Maybe<&2, H.Fees>}) ->
    native(net, payer, dest, units, [M.line(recipient, units)], fees, P.parsed(M.parse(body, payer), net, msg, payer, b)):
  +ls : List<&2, String> = [M.line(recipient, units)]
  +xs : List<&2, M.Transfer> = [M.Transfer{dest, units}]
  %Equal.sym(Result<&2, &2, String, List<&2, M.Transfer>>, M.parse(body, payer), Done{xs}, rows) :
    native(net, payer, dest, units, ls, fees, P.parsed(_, net, msg, payer, b))
  %Equal.sym(Maybe<&2, String>, A.render(payer), Some{signer}, pa) :
    native(net, payer, dest, units, ls, fees, P.rendered(M.request.signer(msg, _, xs), net, payer, xs, b))
  %Equal.sym(Maybe<&2, String>, A.render(dest), Some{recipient}, da) :
    native(net, payer, dest, units, ls, fees, P.rendered(M.request.lines(msg, signer, M.lines.next(_, units, u => Some{[]})), net, payer, xs, b))
  Fee.finish(net, cost => P.native(net, M.address(payer), xs, cost), P.NativeLines{ls}, H.Existing{}, b, fees, paid)

def route(+b: H.Budget, +x: H.Native, msg: B.Bytes) -> Type:
  match x:
    case H.Layout{_, ro, n, data, i, _, _, _}:
      ({H.layout(msg) == None{} : Maybe<&2, H.Native>} & {b == H.Default{} : H.Budget}) |
      ({H.layout(msg) == Some{x} : Maybe<&2, H.Native>} & {H.program(ro, n, data, i) == True{} : Bool})

def bare(+v: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +b: H.Budget, +count: Nat, +tail: B.Bytes, basic: {b == H.Default{} : H.Budget}) ->
    {H.plain(H.Layout{v, ro, n, data, i, b, count, tail}) == H.extended(H.Layout{v, ro, n, data, i, b, count, tail}) : B.Bytes}:
  %Equal.sym(H.Budget, b, H.Default{}, basic) : {H.plain(H.Layout{v, ro, n, data, i, b, count, tail}) == H.extended(H.Layout{v, ro, n, data, i, _, count, tail}) : B.Bytes}
  {==}

def no_budget(+net: String, +payer: B.Bytes, +dest: B.Bytes, +units: B.Bytes, +b: H.Budget, +fees: H.Fees,
    +v: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +count: Nat, +tail: B.Bytes,
    +lines: List<&2, String>, +basic: {b == H.Default{} : H.Budget},
    accepted: native(net, payer, dest, units, lines, fees, P.parsed(M.parse(H.plain(H.Layout{v, ro, n, data, i, b, count, tail}), payer), net,
      H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer, b))) ->
    native(net, payer, dest, units, lines, fees, P.sol(None{}, net, H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer)):
  +x : H.Native = H.Layout{v, ro, n, data, i, b, count, tail}
  +msg = H.extended(x)
  %basic : native(net, payer, dest, units, lines, fees, P.parsed(M.parse(msg, payer), net, msg, payer, _))
  %bare(v, ro, n, data, i, b, count, tail, basic) : native(net, payer, dest, units, lines, fees, P.parsed(M.parse(_, payer), net, msg, payer, b))
  accepted

def signed(+net: String, +payer: B.Bytes, +dest: B.Bytes, +units: B.Bytes, +b: H.Budget, +fees: H.Fees,
    +v: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +count: Nat, +tail: B.Bytes,
    +lines: List<&2, String>, h: route(b, H.Layout{v, ro, n, data, i, b, count, tail}, H.extended(H.Layout{v, ro, n, data, i, b, count, tail})),
    accepted: native(net, payer, dest, units, lines, fees, P.parsed(M.parse(H.plain(H.Layout{v, ro, n, data, i, b, count, tail}), payer), net,
      H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer, b))) ->
    native(net, payer, dest, units, lines, fees, P.decide(P.Sol{}, net, H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer)):
  match h:
    case Inl{(none, basic)}:
      +x : H.Native = H.Layout{v, ro, n, data, i, b, count, tail}
      +msg = H.extended(x)
      %Equal.sym(Maybe<&2, H.Native>, H.layout(msg), None{}, none) : native(net, payer, dest, units, lines, fees, P.sol(_, net, msg, payer))
      no_budget(net, payer, dest, units, b, fees, v, ro, n, data, i, count, tail, lines, basic, accepted)
    case Inr{(layout, program)}:
      +x : H.Native = H.Layout{v, ro, n, data, i, b, count, tail}
      +msg = H.extended(x)
      %Equal.sym(Maybe<&2, H.Native>, H.layout(msg), Some{x}, layout) : native(net, payer, dest, units, lines, fees, P.sol(_, net, msg, payer))
      %Equal.sym(Bool, H.program(ro, n, data, i), True{}, program) : native(net, payer, dest, units, lines, fees, P.select(_, x, net, msg, payer))
      %Equal.sym(Bool, M.same(msg, msg), True{}, R.refl(msg)) : native(net, payer, dest, units, lines, fees, P.reconstructed(_, x, net, msg, payer))
      accepted

def plus(+x: B.Bytes, +y: B.Bytes) ->
    {List.length(&2, Nat, List.append(&2, Nat, x, y)) == Nat.add(List.length(&2, Nat, x), List.length(&2, Nat, y)) : Nat}:
  match x:
    case Nil{}: {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nat, List.append(&2, Nat, rest, y)), Nat.add(List.length(&2, Nat, rest), List.length(&2, Nat, y)), plus(rest, y))

def width(+x: B.Bytes, +y: B.Bytes, +n: Nat, a: {List.length(&2, Nat, x) == 32n : Nat}, b: {List.length(&2, Nat, y) == n : Nat}) ->
    {List.length(&2, Nat, List.append(&2, Nat, x, y)) == 32n+n : Nat}:
  %a : {List.length(&2, Nat, List.append(&2, Nat, x, y)) == Nat.add(_, n) : Nat}
  %b : {List.length(&2, Nat, List.append(&2, Nat, x, y)) == Nat.add(List.length(&2, Nat, x), _) : Nat}
  plus(x, y)

def split(+ro: Nat, +n: Nat, +data: B.Bytes, +body: B.Bytes, +size: {List.length(&2, Nat, data) == Nat.mul(32n, 1n+n) : Nat}) ->
    {H.layout(1n <> 0n <> ro <> n <> List.append(&2, Nat, data, body)) == H.layout.body(False{}, ro, n, data, body) : Maybe<&2, H.Native>}:
  +raw = List.append(&2, Nat, data, body)
  +k = Nat.mul(32n, 1n+n)
  take : {List.take(&2, Nat, raw, k) == data : B.Bytes} = (%size : {List.take(&2, Nat, raw, _) == data : B.Bytes}; Z.append.take(data, body))
  drop : {List.drop(&2, Nat, raw, k) == body : B.Bytes} = (%size : {List.drop(&2, Nat, raw, _) == body : B.Bytes}; Z.append.drop(data, body))
  %take : {H.layout(1n <> 0n <> ro <> n <> raw) == H.layout.body(False{}, ro, n, _, body) : Maybe<&2, H.Native>}
  %drop : {H.layout(1n <> 0n <> ro <> n <> raw) == H.layout.body(False{}, ro, n, List.take(&2, Nat, raw, k), _) : Maybe<&2, H.Native>}
  {==}

def priced(+data: B.Bytes, +limit: B.Bytes, +price: B.Bytes, +tail: B.Bytes) -> Type:
  +ix = List.append(&2, Nat, limit, 3n <> 0n <> 9n <> 3n <> List.append(&2, Nat, price, 2n <> tail))
  {H.layout.body(False{}, 2n, 4n, data, 3n <> 3n <> 0n <> 5n <> 2n <> ix) ==
   Some{H.Layout{False{}, 2n, 4n, data, 3n, H.Priced{W.from_le(4n, limit), W.from_le(8n, price)}, 1n, 2n <> tail}} : Maybe<&2, H.Native>}

def unpack(+data: B.Bytes, +limit: B.Bytes, +price: B.Bytes, +tail: B.Bytes, l: {List.length(&2, Nat, limit) == 4n : Nat}, p: {List.length(&2, Nat, price) == 8n : Nat}) ->
    priced(data, limit, price, tail):
  E.fixed(4n, limit, xs => priced(data, xs, price, tail), l, +a => +b => +c => +d =>
    E.fixed(8n, price, xs => priced(data, [a,b,c,d], xs, tail), p, +e => +f => +g => +h => +i => +j => +k => +m => {==}))

def restore(+data: B.Bytes, +units: Word(32n), +rate: Word(64n), +limit: B.Bytes, +price: B.Bytes, +tail: B.Bytes,
    left: {List.length(&2, Nat, limit) == 4n : Nat} & {W.from_le(4n, limit) == units : Word(32n)},
    right: {List.length(&2, Nat, price) == 8n : Nat} & {W.from_le(8n, price) == rate : Word(64n)}) ->
    {H.layout.body(False{}, 2n, 4n, data, 3n <> 3n <> 0n <> 5n <> 2n <> List.append(&2, Nat, limit, 3n <> 0n <> 9n <> 3n <> List.append(&2, Nat, price, 2n <> tail))) ==
     Some{H.Layout{False{}, 2n, 4n, data, 3n, H.Priced{units, rate}, 1n, 2n <> tail}} : Maybe<&2, H.Native>}:
  (l, u) = left
  (p, r) = right
  +ix = List.append(&2, Nat, limit, 3n <> 0n <> 9n <> 3n <> List.append(&2, Nat, price, 2n <> tail))
  %u : {H.layout.body(False{}, 2n, 4n, data, 3n <> 3n <> 0n <> 5n <> 2n <> ix) == Some{H.Layout{False{}, 2n, 4n, data, 3n, H.Priced{_, rate}, 1n, 2n <> tail}} : Maybe<&2, H.Native>}
  %r : {H.layout.body(False{}, 2n, 4n, data, 3n <> 3n <> 0n <> 5n <> 2n <> ix) == Some{H.Layout{False{}, 2n, 4n, data, 3n, H.Priced{W.from_le(4n, limit), _}, 1n, 2n <> tail}} : Maybe<&2, H.Native>}
  unpack(data, limit, price, tail, l, p)

def accounts(payer: B.Bytes, dest: B.Bytes, block: B.Bytes) -> B.Bytes:
  programs = List.append(&2, Nat, List.replicate(Nat, 32n, 0n), H.compute())
  List.append(&2, Nat, payer, List.append(&2, Nat, dest, List.append(&2, Nat, programs, block)))

def program(+payer: B.Bytes, +dest: B.Bytes, +block: B.Bytes, p: {List.length(&2, Nat, payer) == 32n : Nat}, d: {List.length(&2, Nat, dest) == 32n : Nat},
    len: {List.length(&2, Nat, accounts(payer, dest, block)) == 160n : Nat}) ->
    {H.program(2n, 4n, accounts(payer, dest, block), 3n) == True{} : Bool}:
  +after = List.append(&2, Nat, List.replicate(Nat, 32n, 0n), List.append(&2, Nat, H.compute(), block))
  +rest = List.append(&2, Nat, dest, after)
  +data = accounts(payer, dest, block)
  %Equal.sym(Nat, List.length(&2, Nat, data), 160n, len) : {(Nat.is_eq(_, 160n) && Nat.is_le(Nat.sub(4n, 2n), 3n) && Nat.is_lt(3n, 4n) && M.same(T.key(data, 96n), H.compute())) == True{} : Bool}
  %Equal.sym(B.Bytes, T.key(data, 96n), T.key(rest, 64n), E.key(payer, rest, 64n, p)) : {M.same(_, H.compute()) == True{} : Bool}
  %Equal.sym(B.Bytes, T.key(rest, 64n), T.key(after, 32n), E.key(dest, after, 32n, d)) : {M.same(_, H.compute()) == True{} : Bool}
  %Equal.sym(B.Bytes, T.key(after, 32n), H.compute(), E.first(H.compute(), block, {==})) : {M.same(_, H.compute()) == True{} : Bool}
  R.refl(H.compute())

def allowed(b: H.Budget) -> Type:
  match b:
    case H.Default{}: Unit
    case H.Limit{_}: Empty
    case H.Priced{_, _}: Unit

def prefix_ok(+payer: B.Bytes, +dest: B.Bytes, +block: B.Bytes, +value: Int.U64, +b: H.Budget,
    +p: {List.length(&2, Nat, payer) == 32n : Nat}, +d: {List.length(&2, Nat, dest) == 32n : Nat}, h: {List.length(&2, Nat, block) == 32n : Nat},
    permit: allowed(b)) -> route(b, H.native(b, payer, dest, block, value), H.extended(H.native(b, payer, dest, block, value))):
  match b:
    case H.Limit{_}:
      match permit:
    case H.Default{}:
      +keys = List.append(&2, Nat, List.replicate(Nat, 32n, 0n), block)
      +data = List.append(&2, Nat, payer, List.append(&2, Nat, dest, keys))
      size = width(payer, List.append(&2, Nat, dest, keys), 96n, p, width(dest, keys, 64n, d, width(List.replicate(Nat, 32n, 0n), block, 32n, {==}, h)))
      Inl{(split(1n, 3n, data, B.instruction(value), size), {==})}
    case H.Priced{+limit, +price}:
      +keys = List.append(&2, Nat, List.replicate(Nat, 32n, 0n), List.append(&2, Nat, H.compute(), block))
      +data = accounts(payer, dest, block)
      +tail = List.drop(&2, Nat, B.instruction(value), 1n)
      +bgt : H.Budget = H.Priced{limit, price}
      +size = width(payer, List.append(&2, Nat, dest, keys), 128n, p, width(dest, keys, 96n, d,
        width(List.replicate(Nat, 32n, 0n), List.append(&2, Nat, H.compute(), block), 64n, {==}, width(H.compute(), block, 32n, {==}, h))))
      +body : B.Bytes = 3n <> H.instructions(bgt, 3n, tail)
      Inr{(Equal.trans(Maybe<&2, H.Native>, H.layout(H.extended(H.native(bgt, payer, dest, block, value))), H.layout.body(False{}, 2n, 4n, data, body),
        Some{H.native(bgt, payer, dest, block, value)}, split(2n, 4n, data, body, size),
        restore(data, limit, price, List.reverse(&2, Nat, W.octets(4n, limit, [])), B.little(Int.U64{price}), List.drop(&2, Nat, B.instruction(value), 2n), E.little_endian(4n, limit), E.little_endian(8n, price))),
        program(payer, dest, block, p, d, size))}

def window(+xs: B.Bytes, +ys: B.Bytes) ->
    {M.window(List.length(&2, Nat, xs), List.append(&2, Nat, xs, ys)) == Done{M.Span{xs, ys}} : Result<&2, &2, String, M.Span>}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      Equal.cong(Result<&2, &2, String, M.Span>, Result<&2, &2, String, M.Span>, a => M.window.prepend(h, a),
        M.window(List.length(&2, Nat, t), List.append(&2, Nat, t, ys)), Done{M.Span{t, ys}}, window(t, ys))

def read32(+xs: B.Bytes, +ys: B.Bytes, size: {List.length(&2, Nat, xs) == 32n : Nat}) ->
    {M.window(32n, List.append(&2, Nat, xs, ys)) == Done{M.Span{xs, ys}} : Result<&2, &2, String, M.Span>}:
  %size : {M.window(_, List.append(&2, Nat, xs, ys)) == Done{M.Span{xs, ys}} : Result<&2, &2, String, M.Span>}
  window(xs, ys)

def one(+n: Nat, +xs: B.Bytes, +ys: B.Bytes, +seen: List<&2, B.Bytes>, +keys: List<&2, B.Bytes>, +rest: B.Bytes,
    size: {List.length(&2, Nat, xs) == 32n : Nat}, fresh: {M.contains(seen, xs) == False{} : Bool},
    later: {M.accounts(n, ys, xs <> seen) == Done{M.Accounts{keys, rest}} : Result<&2, &2, String, M.Accounts>}) ->
    {M.accounts(1n+n, List.append(&2, Nat, xs, ys), seen) == Done{M.Accounts{xs <> keys, rest}} : Result<&2, &2, String, M.Accounts>}:
  %Equal.sym(Result<&2, &2, String, M.Span>, M.window(32n, List.append(&2, Nat, xs, ys)), Done{M.Span{xs, ys}}, read32(xs, ys, size)) :
    {Result.bind(&2, &2, String, M.Span, M.Accounts, _, +w => (do Result<&2, &2, String, M.Accounts>:
      +key : B.Bytes = M.span.prefix(w)
      _: Unit <- M.checked(&2, Unit, Bool.not(M.contains(seen, key)), "Duplicate Solana account", Unit{})
      M.accounts.prepend(key, M.accounts(n, M.span.rest(w), key <> seen)))) == Done{M.Accounts{xs <> keys, rest}} : Result<&2, &2, String, M.Accounts>}
  %Equal.sym(Bool, M.contains(seen, xs), False{}, fresh) :
    {Result.bind(&2, &2, String, Unit, M.Accounts, M.checked(&2, Unit, Bool.not(_), "Duplicate Solana account", Unit{}), u => M.accounts.prepend(xs, M.accounts(n, ys, xs <> seen))) == Done{M.Accounts{xs <> keys, rest}} : Result<&2, &2, String, M.Accounts>}
  Equal.cong(Result<&2, &2, String, M.Accounts>, Result<&2, &2, String, M.Accounts>, a => M.accounts.prepend(xs, a), M.accounts(n, ys, xs <> seen), Done{M.Accounts{keys, rest}}, later)

def assoc(+xs: B.Bytes, +ys: B.Bytes, +zs: B.Bytes) ->
    {List.append(&2, Nat, List.append(&2, Nat, xs, ys), zs) == List.append(&2, Nat, xs, List.append(&2, Nat, ys, zs)) : B.Bytes}:
  match xs:
    case Nil{}: {==}
    case Con{+h, +t}:
      Equal.cong(B.Bytes, B.Bytes, x => h <> x, List.append(&2, Nat, List.append(&2, Nat, t, ys), zs), List.append(&2, Nat, t, List.append(&2, Nat, ys, zs)), assoc(t, ys, zs))

def transfer(+payer: B.Bytes, +dest: B.Bytes, other: List<&2, B.Bytes>, +le: B.Bytes) -> Type:
  +keys : List<&2, B.Bytes> = payer <> dest <> List.replicate(Nat, 32n, 0n) <> other
  {M.body(1n <> I.transfer.bytes(2n, 1n, le, []), keys, 2n, False{}) == Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}

def tail(+payer: B.Bytes, +dest: B.Bytes, +other: List<&2, B.Bytes>, +block: B.Bytes, +le: B.Bytes,
    h: {List.length(&2, Nat, block) == 32n : Nat}, e: {List.length(&2, Nat, le) == 8n : Nat}) ->
    {M.account.tail(M.Accounts{dest <> List.replicate(Nat, 32n, 0n) <> other, List.append(&2, Nat, block, 1n <> I.transfer.bytes(2n, 1n, le, []))}, payer, 2n, False{}) ==
      Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}:
  +ix : B.Bytes = 1n <> I.transfer.bytes(2n, 1n, le, [])
  +keys : List<&2, B.Bytes> = payer <> dest <> List.replicate(Nat, 32n, 0n) <> other
  %Equal.sym(Result<&2, &2, String, M.Span>, M.window(32n, List.append(&2, Nat, block, ix)), Done{M.Span{block, ix}}, read32(block, ix, h)) :
    {Result.bind(&2, &2, String, M.Span, List<&2, M.Transfer>, _, w => M.body(M.span.rest(w), keys, 2n, False{})) == Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}
  E.fixed(8n, le, xs => transfer(payer, dest, other, xs), e, +a => +b => +c => +d => +f => +g => +i => +j => {==})

def header(+n: Nat, +ro: Nat, +payer: B.Bytes, +dest: B.Bytes, +rest: B.Bytes, +keys: List<&2, B.Bytes>, +body: B.Bytes, +le: B.Bytes,
    enough: {Nat.is_le(Nat.mul(32n, Nat.add(n, 1n)), List.length(&2, Nat, List.append(&2, Nat, payer, rest))) == True{} : Bool},
    p: {List.length(&2, Nat, payer) == 32n : Nat},
    got: {M.accounts(Nat.sub(n, 1n), rest, [payer]) == Done{M.Accounts{keys, body}} : Result<&2, &2, String, M.Accounts>},
    pay: {M.account.tail(M.Accounts{keys, body}, payer, Nat.sub(n, ro), False{}) == Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}) ->
    {M.header.sized(List.append(&2, Nat, payer, rest), payer, n, ro, False{}) == Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}:
  +xs = List.append(&2, Nat, payer, rest)
  +rows : List<&2, M.Transfer> = [M.Transfer{dest, le}]
  %Equal.sym(Bool, Nat.is_le(Nat.mul(32n, Nat.add(n, 1n)), List.length(&2, Nat, xs)), True{}, enough) :
    {Result.bind(&2, &2, String, Unit, List<&2, M.Transfer>, M.checked(&2, Unit, _, "Truncated Solana accounts or blockhash", Unit{}), u => M.header.fields(xs, payer, n, ro, False{})) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  %Equal.sym(Result<&2, &2, String, M.Span>, M.window(32n, xs), Done{M.Span{payer, rest}}, read32(payer, rest, p)) :
    {Result.bind(&2, &2, String, M.Span, List<&2, M.Transfer>, _, +w => (do Result<&2, &2, String, List<&2, M.Transfer>>:
      +first : B.Bytes = M.span.prefix(w)
      _: Unit <- M.checked(&2, Unit, M.same(first, payer), "Solana fee payer does not match the derived key", Unit{})
      parts : M.Accounts <- M.accounts(Nat.sub(n, 1n), M.span.rest(w), [first])
      M.account.tail(parts, first, Nat.sub(n, ro), False{}))) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  %Equal.sym(Bool, M.same(payer, payer), True{}, R.refl(payer)) :
    {Result.bind(&2, &2, String, Unit, List<&2, M.Transfer>, M.checked(&2, Unit, _, "Solana fee payer does not match the derived key", Unit{}), u =>
      Result.bind(&2, &2, String, M.Accounts, List<&2, M.Transfer>, M.accounts(Nat.sub(n, 1n), rest, [payer]), parts => M.account.tail(parts, payer, Nat.sub(n, ro), False{}))) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  %Equal.sym(Result<&2, &2, String, M.Accounts>, M.accounts(Nat.sub(n, 1n), rest, [payer]), Done{M.Accounts{keys, body}}, got) :
    {Result.bind(&2, &2, String, M.Accounts, List<&2, M.Transfer>, _, parts => M.account.tail(parts, payer, Nat.sub(n, ro), False{})) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  pay

def long_enough(+n: Nat, +rest: Nat, +xs: B.Bytes, len: {List.length(&2, Nat, xs) == Nat.add(n, rest) : Nat}) ->
    {Nat.is_le(n, List.length(&2, Nat, xs)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Nat, xs), Nat.add(n, rest), len) : {Nat.is_le(n, _) == True{} : Bool}
  N.le_add_right(n, rest)

def data(+payer: B.Bytes, +dest: B.Bytes, +suffix: B.Bytes) -> B.Bytes:
  List.append(&2, Nat, payer, List.append(&2, Nat, dest, suffix))

def rows(+payer: B.Bytes, +dest: B.Bytes, +suffix: B.Bytes, +ix: B.Bytes, +le: B.Bytes, +n: Nat, +ro: Nat, +keys: List<&2, B.Bytes>, +body: B.Bytes,
    +p: {List.length(&2, Nat, payer) == 32n : Nat}, d: {List.length(&2, Nat, dest) == 32n : Nat}, fresh: {M.contains([payer], dest) == False{} : Bool},
    len: {List.length(&2, Nat, data(payer, dest, suffix)) == Nat.mul(32n, Nat.add(2n+n, 1n)) : Nat},
    extra: {M.accounts(n, List.append(&2, Nat, suffix, ix), [dest, payer]) == Done{M.Accounts{keys, body}} : Result<&2, &2, String, M.Accounts>},
    pay: {M.account.tail(M.Accounts{dest <> keys, body}, payer, Nat.sub(2n+n, ro), False{}) == Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}) ->
    {M.header.sized(List.append(&2, Nat, data(payer, dest, suffix), ix), payer, 2n+n, ro, False{}) == Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}:
  +middle = List.append(&2, Nat, dest, suffix)
  +all = data(payer, dest, suffix)
  +xs = List.append(&2, Nat, all, ix)
  +k = Nat.mul(32n, Nat.add(2n+n, 1n))
  +after = List.append(&2, Nat, suffix, ix)
  +rest = List.append(&2, Nat, dest, after)
  +flat : {xs == List.append(&2, Nat, payer, rest) : B.Bytes} =
    Equal.trans(B.Bytes, xs, List.append(&2, Nat, payer, List.append(&2, Nat, middle, ix)), List.append(&2, Nat, payer, rest), assoc(payer, middle, ix),
      Equal.cong(B.Bytes, B.Bytes, ys => List.append(&2, Nat, payer, ys), List.append(&2, Nat, middle, ix), rest, assoc(dest, suffix, ix)))
  enough : {Nat.is_le(k, List.length(&2, Nat, List.append(&2, Nat, payer, rest))) == True{} : Bool} =
    (%flat : {Nat.is_le(k, List.length(&2, Nat, _)) == True{} : Bool}
     long_enough(k, List.length(&2, Nat, ix), xs, (%len : {List.length(&2, Nat, xs) == Nat.add(_, List.length(&2, Nat, ix)) : Nat}; plus(all, ix))))
  %Equal.sym(B.Bytes, xs, List.append(&2, Nat, payer, rest), flat) : {M.header.sized(_, payer, 2n+n, ro, False{}) == Done{[M.Transfer{dest, le}]} : Result<&2, &2, String, List<&2, M.Transfer>>}
  header(2n+n, ro, payer, dest, rest, dest <> keys, body, le, enough, p, one(n, dest, after, [payer], keys, body, d, fresh, extra), pay)

def system() -> B.Bytes:
  List.replicate(Nat, 32n, 0n)

def unique(+payer: B.Bytes, +dest: B.Bytes, b: H.Budget) -> Type:
  match b:
    case H.Default{}: Unit
    case H.Limit{_}: Empty
    case H.Priced{_, _}: {M.contains([system(), dest, payer], H.compute()) == False{} : Bool}

def parsed(+payer: B.Bytes, +dest: B.Bytes, +block: B.Bytes, +value: Int.U64, +b: H.Budget,
    +p: {List.length(&2, Nat, payer) == 32n : Nat}, +d: {List.length(&2, Nat, dest) == 32n : Nat}, +h: {List.length(&2, Nat, block) == 32n : Nat},
    e: {List.length(&2, Nat, B.little(value)) == 8n : Nat},
    fresh: {M.contains([payer], dest) == False{} : Bool}, sys: {M.contains([dest, payer], system()) == False{} : Bool}, distinct: unique(payer, dest, b)) ->
    {M.parse(H.plain(H.native(b, payer, dest, block, value)), payer) == Done{[M.Transfer{dest, B.little(value)}]} : Result<&2, &2, String, List<&2, M.Transfer>>}:
  match b:
    case H.Limit{_}:
      match distinct:
    case H.Default{}:
      +suffix = List.append(&2, Nat, system(), block)
      +body = List.append(&2, Nat, block, B.instruction(value))
      size = width(payer, List.append(&2, Nat, dest, suffix), 96n, p, width(dest, suffix, 64n, d, width(system(), block, 32n, {==}, h)))
      rows(payer, dest, suffix, B.instruction(value), B.little(value), 1n, 1n, [system()], body, p, d, fresh, size,
        one(0n, system(), body, [dest, payer], [], body, {==}, sys, {==}), tail(payer, dest, [], block, B.little(value), h, e))
    case H.Priced{_, _}:
      +compute = List.append(&2, Nat, H.compute(), block)
      +suffix = List.append(&2, Nat, system(), compute)
      +body = List.append(&2, Nat, block, B.instruction(value))
      size = width(payer, List.append(&2, Nat, dest, suffix), 128n, p, width(dest, suffix, 96n, d, width(system(), compute, 64n, {==}, width(H.compute(), block, 32n, {==}, h))))
      last = one(0n, H.compute(), body, [system(), dest, payer], [], body, {==}, distinct, {==})
      rows(payer, dest, suffix, B.instruction(value), B.little(value), 2n, 2n, [system(), H.compute()], body, p, d, fresh, size,
        one(1n, system(), List.append(&2, Nat, H.compute(), body), [dest, payer], [H.compute()], body, {==}, sys, last),
        tail(payer, dest, [H.compute()], block, B.little(value), h, e))

def size64(+value: Int.U64) -> {List.length(&2, Nat, B.little(value)) == 8n : Nat}:
  Int.U64{+w} = value
  Pair.fst({List.length(&2, Nat, B.little(Int.U64{w})) == 8n : Nat}, {W.from_le(8n, B.little(Int.U64{w})) == w : Word(64n)}, E.little_endian(8n, w))

# The wallet parses the body without the compute instructions before it saves a plan.
law prepared_native:
  for +net: String
  for +payer: B.Bytes
  for +dest: B.Bytes
  for +block: B.Bytes
  for +value: Int.U64
  for +b: H.Budget
  for +fees: H.Fees
  for +signer: String
  for +recipient: String
  for pa: {A.render(payer) == Some{signer} : Maybe<&2, String>}
  for da: {A.render(dest) == Some{recipient} : Maybe<&2, String>}
  for paid: {H.fees(H.Existing{}, b) == Some{fees} : Maybe<&2, H.Fees>}
  for +p: {List.length(&2, Nat, payer) == 32n : Nat}
  for +d: {List.length(&2, Nat, dest) == 32n : Nat}
  for +h: {List.length(&2, Nat, block) == 32n : Nat}
  for permit: allowed(b)
  for fresh: {M.contains([payer], dest) == False{} : Bool}
  for sys: {M.contains([dest, payer], system()) == False{} : Bool}
  for distinct: unique(payer, dest, b)
  native(net, payer, dest, B.little(value), [M.line(recipient, B.little(value))], fees,
    P.decide(P.Sol{}, net, H.extended(H.native(b, payer, dest, block, value)), payer))

def prepared_native(net, payer, dest, block, value, b, fees, signer, recipient, pa, da, paid, p, d, h, permit, fresh, sys, distinct):
  rows = parsed(payer, dest, block, value, b, p, d, h, size64(value), fresh, sys, distinct)
  prefix = prefix_ok(payer, dest, block, value, b, p, d, h, permit)
  +x = H.native(b, payer, dest, block, value)
  +has = Nat.is_lt(0n, H.count(b))
  programs = List.append(&2, Nat, List.replicate(Nat, 32n, 0n), Bool.pick(Unit -> B.Bytes, has, _ => H.compute(), _ => [])(Unit{}))
  data = List.append(&2, Nat, payer, List.append(&2, Nat, dest, List.append(&2, Nat, programs, block)))
  signed(net, payer, dest, B.little(value), b, fees, False{}, Bool.pick(Nat, has, 2n, 1n), Bool.pick(Nat, has, 4n, 3n), data, 3n, 1n,
    List.drop(&2, Nat, B.instruction(value), 1n), [M.line(recipient, B.little(value))], prefix,
    parse(net, payer, dest, B.little(value), b, fees, H.extended(x), H.plain(x), signer, recipient, pa, da, rows, paid))
