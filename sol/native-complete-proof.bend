import Base
import ./shape.bend as H
import ./build.bend as B
import ./policy.bend as P
import ./message.bend as M
import ./address.bend as A
import ./returned-proof.bend as R
import ./invoice-proof.bend as Fee
import ./native-layout-proof.bend as L
import ./native-accounts-proof.bend as K
import ./native-instructions-proof.bend as J

def packet(+payer: B.Bytes, +rows: B.Rows, +block: B.Bytes, +b: H.Budget) -> Data:
  {Nat.is_le(List.length(&2, Nat, H.native(False{}, b, payer, rows, block)), 1167n) == True{} : Bool}

# A recipient equal to the System Program would make the account table ambiguous.
law complete:
  for +net: String
  for +payer: B.Bytes
  for +dest: B.Bytes
  for +le: B.Bytes
  for +rest: B.Rows
  for +block: B.Bytes
  for +b: H.Budget
  for +fees: H.Fees
  for +signer: String
  for +lines: List<&2, String>
  for +p: {List.length(&2, Nat, payer) == 32n : Nat}
  for +h: {List.length(&2, Nat, block) == 32n : Nat}
  for +sizes: K.sized(B.recipients(M.Transfer{dest, le} <> rest))
  for amounts: J.widths(M.Transfer{dest, le} <> rest)
  for unique: L.unique(payer, B.recipients(M.Transfer{dest, le} <> rest), b)
  for header: L.header(B.recipients(M.Transfer{dest, le} <> rest), b)
  for count: L.valid(M.Transfer{dest, le} <> rest)
  for total: {Nat.is_lt(Nat.add(H.count(b), 1n+List.length(&2, M.Transfer, rest)), 128n) == True{} : Bool}

  for valid: {P.valid(M.Transfer{dest, le} <> rest, payer) == True{} : Bool}
  for paid: {H.fees(H.Existing{}, b) == Some{fees} : Maybe<&2, H.Fees>}
  for fits: {P.fits(B.total(M.Transfer{dest, le} <> rest), H.fees(H.Existing{}, b)) == True{} : Bool}
  for pa: {A.render(payer) == Some{signer} : Maybe<&2, String>}
  for rendered: {M.lines(M.Transfer{dest, le} <> rest) == Some{lines} : Maybe<&2, List<&2, String>>}
  for size: packet(payer, M.Transfer{dest, le} <> rest, block, b)
  {P.prepare(net, payer, M.Transfer{dest, le} <> rest, block, b) == Done{H.native(False{}, b, payer, M.Transfer{dest, le} <> rest, block)} : P.Prepared}

def native(+net: String, payer: B.Bytes, +rows: B.Rows, b: H.Budget, lines: List<&2, String>, fees: H.Fees, result: P.Decision) -> Type:
  Fee.accepts(net, cost => P.native(net, M.address(payer), rows, cost), P.NativeLines{lines, rows, b}, result, Some{fees})

def parse(+net: String, +payer: B.Bytes, +rows: B.Rows, +b: H.Budget, +fees: H.Fees, +msg: B.Bytes, +body: B.Bytes,
    +signer: String, +lines: List<&2, String>, pa: {A.render(payer) == Some{signer} : Maybe<&2, String>}, rendered: {M.lines(rows) == Some{lines} : Maybe<&2, List<&2, String>>},
    decoded: {M.parse(body, payer) == Done{rows} : Result<&2, &2, String, B.Rows>},
    canonical: {H.canonical(msg, payer, rows, b) == msg : B.Bytes}, valid: {P.valid(rows, payer) == True{} : Bool},
    fits: {P.fits(B.total(rows), H.fees(H.Existing{}, b)) == True{} : Bool}, paid: {H.fees(H.Existing{}, b) == Some{fees} : Maybe<&2, H.Fees>}) ->
    native(net, payer, rows, b, lines, fees, P.parsed(M.parse(body, payer), net, msg, payer, b)):
  +enough = P.fits(B.total(rows), H.fees(H.Existing{}, b))
  +same = M.same(msg, H.canonical(msg, payer, rows, b))
  equal : {same == True{} : Bool} = (%Equal.sym(B.Bytes, H.canonical(msg, payer, rows, b), msg, canonical) : {M.same(msg, _) == True{} : Bool}; R.refl(msg))
  %Equal.sym(Result<&2, &2, String, B.Rows>, M.parse(body, payer), Done{rows}, decoded) : native(net, payer, rows, b, lines, fees, P.parsed(_, net, msg, payer, b))
  %Equal.sym(Bool, same, True{}, equal) : native(net, payer, rows, b, lines, fees, P.guarded(Bool.and(_, P.valid(rows, payer) && enough), msg, net, payer, rows, b))
  %Equal.sym(Bool, P.valid(rows, payer), True{}, valid) : native(net, payer, rows, b, lines, fees, P.guarded(Bool.and(_, enough), msg, net, payer, rows, b))
  %Equal.sym(Bool, enough, True{}, fits) : native(net, payer, rows, b, lines, fees, P.guarded(_, msg, net, payer, rows, b))
  %Equal.sym(Maybe<&2, String>, A.render(payer), Some{signer}, pa) : native(net, payer, rows, b, lines, fees, P.rendered(M.request.signer(msg, _, rows), net, payer, rows, b))
  %Equal.sym(Maybe<&2, List<&2, String>>, M.lines(rows), Some{lines}, rendered) : native(net, payer, rows, b, lines, fees, P.rendered(M.request.lines(msg, signer, _), net, payer, rows, b))
  Fee.finish(net, cost => P.native(net, M.address(payer), rows, cost), P.NativeLines{lines, rows, b}, H.Existing{}, b, fees, paid)

def bare(+v: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +b: H.Budget, +count: Nat, +tail: B.Bytes, basic: {b == H.Default{} : H.Budget}) ->
    {H.plain(H.Layout{v, ro, n, data, i, b, count, tail}) == H.extended(H.Layout{v, ro, n, data, i, b, count, tail}) : B.Bytes}:
  %Equal.sym(H.Budget, b, H.Default{}, basic) : {H.plain(H.Layout{v, ro, n, data, i, b, count, tail}) == H.extended(H.Layout{v, ro, n, data, i, _, count, tail}) : B.Bytes}
  {==}

def no_budget(+net: String, +payer: B.Bytes, +rows: B.Rows, +b: H.Budget, +fees: H.Fees,
    +v: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +count: Nat, +tail: B.Bytes,
    +lines: List<&2, String>, +basic: {b == H.Default{} : H.Budget},
    accepted: native(net, payer, rows, b, lines, fees, P.parsed(M.parse(H.plain(H.Layout{v, ro, n, data, i, b, count, tail}), payer), net,
      H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer, b))) ->
    native(net, payer, rows, b, lines, fees, P.sol(None{}, net, H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer)):
  +x : H.Native = H.Layout{v, ro, n, data, i, b, count, tail}
  +msg = H.extended(x)
  %basic : native(net, payer, rows, b, lines, fees, P.parsed(M.parse(msg, payer), net, msg, payer, _))
  %bare(v, ro, n, data, i, b, count, tail, basic) : native(net, payer, rows, b, lines, fees, P.parsed(M.parse(_, payer), net, msg, payer, b))
  accepted

def signed(+net: String, +payer: B.Bytes, +rows: B.Rows, +b: H.Budget, +fees: H.Fees,
    +v: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat, +count: Nat, +tail: B.Bytes,
    +lines: List<&2, String>, h: L.route(b, H.Layout{v, ro, n, data, i, b, count, tail}, H.extended(H.Layout{v, ro, n, data, i, b, count, tail})),
    accepted: native(net, payer, rows, b, lines, fees, P.parsed(M.parse(H.plain(H.Layout{v, ro, n, data, i, b, count, tail}), payer), net,
      H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer, b))) ->
    native(net, payer, rows, b, lines, fees, P.decide(P.Sol{}, net, H.extended(H.Layout{v, ro, n, data, i, b, count, tail}), payer)):
  match h:
    case Inl{(none, basic)}:
      +x : H.Native = H.Layout{v, ro, n, data, i, b, count, tail}
      +msg = H.extended(x)
      %Equal.sym(Maybe<&2, H.Native>, H.layout(msg), None{}, none) : native(net, payer, rows, b, lines, fees, P.sol(_, net, msg, payer))
      no_budget(net, payer, rows, b, fees, v, ro, n, data, i, count, tail, lines, basic, accepted)
    case Inr{(layout, program)}:
      +x : H.Native = H.Layout{v, ro, n, data, i, b, count, tail}
      +msg = H.extended(x)
      %Equal.sym(Maybe<&2, H.Native>, H.layout(msg), Some{x}, layout) : native(net, payer, rows, b, lines, fees, P.sol(_, net, msg, payer))
      %Equal.sym(Bool, H.program(ro, n, data, i), True{}, program) : native(net, payer, rows, b, lines, fees, P.select(_, x, net, msg, payer))
      %Equal.sym(Bool, M.same(msg, msg), True{}, R.refl(msg)) : native(net, payer, rows, b, lines, fees, P.reconstructed(_, x, net, msg, payer))
      accepted

def identical(+rows: B.Rows) -> {P.same_rows(rows, rows) == True{} : Bool}:
  match rows:
    case Nil{}: {==}
    case M.Transfer{+key, +le} <> +tail:
      %Equal.sym(Bool, M.same(key, key), True{}, R.refl(key)) : {Bool.and(_, Bool.and(M.same(le, le), P.same_rows(tail, tail))) == True{} : Bool}
      %Equal.sym(Bool, M.same(le, le), True{}, R.refl(le)) : {Bool.and(_, P.same_rows(tail, tail)) == True{} : Bool}
      identical(tail)

def export(+net: String, +payer: B.Bytes, +rows: B.Rows, +block: B.Bytes, +b: H.Budget, +fees: H.Fees, +lines: List<&2, String>,
    size: packet(payer, rows, block, b), hash: {H.block(H.native(False{}, b, payer, rows, block)) == block : B.Bytes},
    accepted: native(net, payer, rows, b, lines, fees, P.decide(P.Sol{}, net, H.native(False{}, b, payer, rows, block), payer))) ->
    {P.prepare(net, payer, rows, block, b) == Done{H.native(False{}, b, payer, rows, block)} : P.Prepared}:
  H.Fees{_, _, +cost} = fees
  (+extra, signed) = accepted
  +msg = H.native(False{}, b, payer, rows, block)
  +decision = P.decide(P.Sol{}, net, msg, payer)
  +result : P.Decision = Done{P.Accepted{net, P.native(net, M.address(payer), rows, cost), P.NativeLines{lines, rows, b}, extra}}
  +ix = H.instructions(b, 0n, [])
  +same = M.same(ix, ix)
  %Equal.sym(Bool, Nat.is_le(List.length(&2, Nat, msg), 1167n), True{}, size) :
    {Result.bind(&2, &2, String, Unit, B.Bytes, M.checked(&2, Unit, _, "Solana transaction exceeds 1232 bytes", Unit{}), u => P.confirm(decision, msg, rows, block, b)) == Done{msg} : P.Prepared}
  %Equal.sym(P.Decision, decision, result, signed) : {P.confirm(_, msg, rows, block, b) == Done{msg} : P.Prepared}
  %Equal.sym(Bool, P.same_rows(rows, rows), True{}, identical(rows)) :
    {M.checked(&2, B.Bytes, Bool.and(_, Bool.and(M.same(H.block(msg), block), same)), "SOL message differs from requested payments", msg) == Done{msg} : P.Prepared}
  %Equal.sym(B.Bytes, H.block(msg), block, hash) :
    {M.checked(&2, B.Bytes, Bool.and(M.same(_, block), same), "SOL message differs from requested payments", msg) == Done{msg} : P.Prepared}
  %Equal.sym(Bool, M.same(block, block), True{}, R.refl(block)) : {M.checked(&2, B.Bytes, Bool.and(_, same), "SOL message differs from requested payments", msg) == Done{msg} : P.Prepared}
  %Equal.sym(Bool, same, True{}, R.refl(ix)) : {M.checked(&2, B.Bytes, _, "SOL message differs from requested payments", msg) == Done{msg} : P.Prepared}
  {==}

def admitted(+net: String,
    +payer: B.Bytes,
    +dest: B.Bytes,
    +le: B.Bytes,
    +rest: B.Rows,
    +block: B.Bytes,
    +b: H.Budget,
    +fees: H.Fees,
    +signer: String,
    +lines: List<&2, String>,
    +p: {List.length(&2, Nat, payer) == 32n : Nat},
    +h: {List.length(&2, Nat, block) == 32n : Nat},
    +sizes: K.sized(B.recipients(M.Transfer{dest, le} <> rest)),
    amounts: J.widths(M.Transfer{dest, le} <> rest),
    unique: L.unique(payer, B.recipients(M.Transfer{dest, le} <> rest), b),
    header: L.header(B.recipients(M.Transfer{dest, le} <> rest), b),
    count: L.valid(M.Transfer{dest, le} <> rest),
    total: {Nat.is_lt(Nat.add(H.count(b), 1n+List.length(&2, M.Transfer, rest)), 128n) == True{} : Bool},
    valid: {P.valid(M.Transfer{dest, le} <> rest, payer) == True{} : Bool},
    paid: {H.fees(H.Existing{}, b) == Some{fees} : Maybe<&2, H.Fees>},
    fits: {P.fits(B.total(M.Transfer{dest, le} <> rest), H.fees(H.Existing{}, b)) == True{} : Bool},
    pa: {A.render(payer) == Some{signer} : Maybe<&2, String>},
    rendered: {M.lines(M.Transfer{dest, le} <> rest) == Some{lines} : Maybe<&2, List<&2, String>>}) ->
    native(net, payer, M.Transfer{dest, le} <> rest, b, lines, fees, P.decide(P.Sol{}, net, H.native(False{}, b, payer, M.Transfer{dest, le} <> rest, block), payer)):
  +rows : B.Rows = M.Transfer{dest, le} <> rest
  +keys = B.recipients(rows)
  +x = L.layout(payer, keys, rows, block, b)
  +msg = H.native(False{}, b, payer, rows, block)
  +hash = L.recent(payer, keys, rows, block, b, p, sizes, h)
  canonical : {H.canonical(msg, payer, rows, b) == msg : B.Bytes} = Equal.cong(B.Bytes, B.Bytes, z => H.native(False{}, b, payer, rows, z), H.block(msg), block, hash)
  parsed = L.parsed(payer, keys, rows, block, b, p, sizes, h, unique, header, count, J.instructions(rows, payer, L.extra(b), amounts))
  prefix = L.prefix(payer, keys, dest, le, rest, block, b, p, sizes, h, total)
  +i : Nat = 1n+List.length(&2, B.Bytes, keys)
  signed(net, payer, rows, b, fees, False{}, L.ro(b), 1n+K.count(keys, L.ro(b)), B.accounts(payer <> keys, L.suffix(b, block)), 1n+i,
      List.length(&2, M.Transfer, rows), B.transfers(rows, keys, i, []), lines, prefix,
      parse(net, payer, rows, b, fees, msg, H.plain(x), signer, lines, pa, rendered, parsed, canonical, valid, fits, paid))

def complete(net, payer, dest, le, rest, block, b, fees, signer, lines, p, h, sizes, amounts, unique, header, count, total, valid, paid, fits, pa, rendered, size):
  +rows : B.Rows = M.Transfer{dest, le} <> rest
  hash = L.recent(payer, B.recipients(rows), rows, block, b, p, sizes, h)
  export(net, payer, rows, block, b, fees, lines, size, hash,
    admitted(net, payer, dest, le, rest, block, b, fees, signer, lines, p, h, sizes, amounts, unique, header, count, total, valid, paid, fits, pa, rendered))
