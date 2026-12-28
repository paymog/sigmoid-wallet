import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./token.bend as T
import ./octets-proof.bend as E
import ./shape.bend as H
import ./build.bend as B
import ./message.bend as M
import ./returned-proof.bend as R
import ./PROOF.bend as Z

import ./native-instructions-proof.bend as J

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

def header(+n: Nat, +ro: Nat, +payer: B.Bytes, +rest: B.Bytes, +keys: List<&2, B.Bytes>, +body: B.Bytes, +rows: B.Rows,
    enough: {Nat.is_le(Nat.mul(32n, Nat.add(n, 1n)), List.length(&2, Nat, List.append(&2, Nat, payer, rest))) == True{} : Bool},
    p: {List.length(&2, Nat, payer) == 32n : Nat},
    got: {M.accounts(Nat.sub(n, 1n), rest, [payer]) == Done{M.Accounts{keys, body}} : Result<&2, &2, String, M.Accounts>},
    pay: {M.account.tail(M.Accounts{keys, body}, payer, Nat.sub(n, ro), False{}) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}) ->
    {M.header.sized(List.append(&2, Nat, payer, rest), payer, n, ro, False{}) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}:
  +xs = List.append(&2, Nat, payer, rest)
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

def count(keys: B.Keys, ro: Nat) -> Nat: Nat.add(List.length(&2, B.Bytes, keys), ro)

def sized(keys: B.Keys) -> Data:
  match keys:
    case Nil{}: Unit
    case key <> tail: +Sigma<{List.length(&2, Nat, key) == 32n : Nat}, _ => sized(tail)>

def skip(+keys: B.Keys, +suffix: B.Bytes, +ix: B.Bytes, +ro: Nat, sizes: sized(keys)) ->
    {T.key(List.append(&2, Nat, B.accounts(keys, suffix), ix), Nat.mul(count(keys, ro), 32n)) == T.key(List.append(&2, Nat, suffix, ix), Nat.mul(ro, 32n)) : B.Bytes}:
  match keys:
    case Nil{}: {==}
    case +k <> +tail:
      (size, next) = sizes
      +data = B.accounts(tail, suffix)
      +rest = List.append(&2, Nat, data, ix)
      +n = Nat.mul(count(tail, ro), 32n)
      %Equal.sym(B.Bytes, List.append(&2, Nat, List.append(&2, Nat, k, data), ix), List.append(&2, Nat, k, rest), assoc(k, data, ix)) :
        {T.key(_, 32n+n) == T.key(List.append(&2, Nat, suffix, ix), Nat.mul(ro, 32n)) : B.Bytes}
      %Equal.sym(B.Bytes, T.key(List.append(&2, Nat, k, rest), 32n+n), T.key(rest, n), E.key(k, rest, n, size)) :
        {_ == T.key(List.append(&2, Nat, suffix, ix), Nat.mul(ro, 32n)) : B.Bytes}
      skip(tail, suffix, ix, ro, next)

def length(+keys: B.Keys, +suffix: B.Bytes, +ro: Nat, sizes: sized(keys), last: {List.length(&2, Nat, suffix) == Nat.mul(1n+ro, 32n) : Nat}) ->
    {List.length(&2, Nat, B.accounts(keys, suffix)) == Nat.mul(1n+count(keys, ro), 32n) : Nat}:
  match keys:
    case Nil{}: last
    case +k <> +tail:
      (size, next) = sizes
      width(k, B.accounts(tail, suffix), Nat.mul(1n+count(tail, ro), 32n), size, length(tail, suffix, ro, next, last))

def bytes(+keys: B.Keys, +suffix: B.Bytes, +ro: Nat, sizes: sized(keys), last: {List.length(&2, Nat, suffix) == Nat.mul(1n+ro, 32n) : Nat}) ->
    {List.length(&2, Nat, B.accounts(keys, suffix)) == Nat.mul(32n, 1n+count(keys, ro)) : Nat}:
  Equal.trans(Nat, List.length(&2, Nat, B.accounts(keys, suffix)), Nat.mul(1n+count(keys, ro), 32n), Nat.mul(32n, 1n+count(keys, ro)),
    length(keys, suffix, ro, sizes, last), N.mul_comm(1n+count(keys, ro), 32n))

def end(programs: B.Keys, seen: B.Keys) -> Type:
  match programs:
    case Nil{}: Unit
    case +k <> tail: {List.length(&2, Nat, k) == 32n : Nat} & {M.contains(seen, k) == False{} : Bool} & end(tail, k <> seen)

def unique(keys: B.Keys, seen: B.Keys, programs: B.Keys) -> Type:
  match keys:
    case Nil{}: end(programs, seen)
    case +k <> tail:
      {M.contains(seen, k) == False{} : Bool} & unique(tail, k <> seen, programs)

def read(+keys: B.Keys, +seen: B.Keys, +programs: B.Keys, +ro: Nat, +suffix: B.Bytes, +block: B.Bytes, +ix: B.Bytes,
    sizes: sized(keys), ok: unique(keys, seen, programs), last: @+s:B.Keys -> end(programs, s) ->
      {M.accounts(ro, List.append(&2, Nat, suffix, ix), s) == Done{M.Accounts{programs, List.append(&2, Nat, block, ix)}} : Result<&2, &2, String, M.Accounts>}) ->
    {M.accounts(count(keys, ro), List.append(&2, Nat, B.accounts(keys, suffix), ix), seen) == Done{M.Accounts{List.append(&2, B.Bytes, keys, programs), List.append(&2, Nat, block, ix)}} : Result<&2, &2, String, M.Accounts>}:
  match keys:
    case Nil{}: last(seen, ok)
    case +k <> +tail:
      (size, later) = sizes
      (fresh, next) = ok
      +data = B.accounts(tail, suffix)
      +rest = List.append(&2, Nat, data, ix)
      +others = List.append(&2, B.Bytes, tail, programs)
      +body = List.append(&2, Nat, block, ix)
      %Equal.sym(B.Bytes, List.append(&2, Nat, List.append(&2, Nat, k, data), ix), List.append(&2, Nat, k, rest), assoc(k, data, ix)) :
        {M.accounts(1n+count(tail, ro), _, seen) == Done{M.Accounts{k <> others, body}} : Result<&2, &2, String, M.Accounts>}
      one(count(tail, ro), k, rest, seen, others, body, size, fresh, read(tail, k <> seen, programs, ro, suffix, block, ix, later, next, last))

def zero(+x: Nat) -> {Nat.sub(x, 0n) == x : Nat}:
  match x:
    case 0n: {==}
    case 1n+_: {==}

def writable(+ro: Nat, +x: Nat) -> {Nat.sub(Nat.add(x, ro), ro) == x : Nat}:
  match ro:
    case 0n: Equal.trans(Nat, Nat.sub(Nat.add(x, 0n), 0n), Nat.add(x, 0n), x, zero(Nat.add(x, 0n)), N.add_zero(x))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(x, 1n+p), 1n+Nat.add(x, p), N.add_succ(x, p)) : {Nat.sub(_, 1n+p) == x : Nat}
      writable(p, x)

def body(+payer: B.Bytes, +keys: B.Keys, +programs: B.Keys, +block: B.Bytes, +rows: B.Rows, +ro: Nat,
    hash: {List.length(&2, Nat, block) == 32n : Nat},
    valid: {Bool.and(Nat.is_lt(0n, List.length(&2, M.Transfer, rows)), Nat.is_lt(List.length(&2, M.Transfer, rows), 128n)) == True{} : Bool},
    exact: J.exact(rows, keys, payer, programs)) ->
    {M.account.tail(M.Accounts{List.append(&2, B.Bytes, keys, J.sys() <> programs), List.append(&2, Nat, block, List.length(&2, M.Transfer, rows) <> B.transfers(rows, keys, 1n+List.length(&2, B.Bytes, keys), []))}, payer, Nat.sub(1n+count(keys, ro), ro), False{}) == Done{rows} : Result<&2, &2, String, B.Rows>}:
  +system : Nat = 1n+List.length(&2, B.Bytes, keys)
  +ks = J.table(payer, keys, programs)
  +k = List.length(&2, M.Transfer, rows)
  +tail = B.transfers(rows, keys, system, [])
  +ix : B.Bytes = k <> tail
  +raw = List.append(&2, Nat, block, ix)
  %Equal.sym(Nat, Nat.sub(1n+count(keys, ro), ro), system, writable(ro, system)) :
    {Result.bind(&2, &2, String, M.Span, B.Rows, M.window(32n, raw), w => M.body(M.span.rest(w), ks, _, False{})) == Done{rows} : Result<&2, &2, String, B.Rows>}
  %Equal.sym(Result<&2, &2, String, M.Span>, M.window(32n, raw), Done{M.Span{block, ix}}, read32(block, ix, hash)) :
    {Result.bind(&2, &2, String, M.Span, B.Rows, _, w => M.body(M.span.rest(w), ks, system, False{})) == Done{rows} : Result<&2, &2, String, B.Rows>}
  %Equal.sym(Bool, Bool.and(Nat.is_lt(0n, k), Nat.is_lt(k, 128n)), True{}, valid) :
    {Result.bind(&2, &2, String, Unit, B.Rows, M.checked(&2, Unit, _, "Invalid Solana instruction count", Unit{}), u => M.instructions(k, tail, ks, system, False{})) == Done{rows} : Result<&2, &2, String, B.Rows>}
  exact

def frame(+payer: B.Bytes, +keys: B.Keys, +programs: B.Keys, +ro: Nat, +suffix: B.Bytes, +block: B.Bytes, +ix: B.Bytes, +rows: B.Rows,
    +p: {List.length(&2, Nat, payer) == 32n : Nat},
    bounds: {Bool.and(Nat.is_lt(0n, ro), Bool.and(Nat.is_lt(ro, 1n+count(keys, ro)), Nat.is_lt(1n+count(keys, ro), 128n))) == True{} : Bool},
    len: {List.length(&2, Nat, B.accounts(payer <> keys, suffix)) == Nat.mul(32n, 1n+(1n+count(keys, ro))) : Nat},
    got: {M.accounts(count(keys, ro), List.append(&2, Nat, B.accounts(keys, suffix), ix), [payer]) == Done{M.Accounts{List.append(&2, B.Bytes, keys, programs), List.append(&2, Nat, block, ix)}} : Result<&2, &2, String, M.Accounts>},
    pay: {M.account.tail(M.Accounts{List.append(&2, B.Bytes, keys, programs), List.append(&2, Nat, block, ix)}, payer, Nat.sub(1n+count(keys, ro), ro), False{}) == Done{rows} : Result<&2, &2, String, B.Rows>}) ->
    {M.parse(1n <> 0n <> ro <> (1n+count(keys, ro)) <> List.append(&2, Nat, B.accounts(payer <> keys, suffix), ix), payer) == Done{rows} : Result<&2, &2, String, B.Rows>}:
  +data = B.accounts(payer <> keys, suffix)
  +raw = List.append(&2, Nat, data, ix)
  +rest = List.append(&2, Nat, B.accounts(keys, suffix), ix)
  +flat = assoc(payer, B.accounts(keys, suffix), ix)
  +n : Nat = 1n+count(keys, ro)
  +l = Nat.mul(32n, Nat.add(n, 1n))
  full : {List.length(&2, Nat, data) == l : Nat} = (%N.add_comm(1n, n) : {List.length(&2, Nat, data) == Nat.mul(32n, _) : Nat}; len)
  enough : {Nat.is_le(l, List.length(&2, Nat, List.append(&2, Nat, payer, rest))) == True{} : Bool} =
    (%flat : {Nat.is_le(l, List.length(&2, Nat, _)) == True{} : Bool}
     long_enough(l, List.length(&2, Nat, ix), raw, (%full : {List.length(&2, Nat, raw) == Nat.add(_, List.length(&2, Nat, ix)) : Nat}; plus(data, ix))))
  %Equal.sym(Bool, Bool.and(Nat.is_lt(0n, ro), Bool.and(Nat.is_lt(ro, n), Nat.is_lt(n, 128n))), True{}, bounds) :
    {Result.bind(&2, &2, String, Unit, B.Rows, M.checked(&2, Unit, _, "Invalid Solana account header", Unit{}), u => M.header.sized(raw, payer, n, ro, False{})) == Done{rows} : Result<&2, &2, String, B.Rows>}
  %Equal.sym(B.Bytes, raw, List.append(&2, Nat, payer, rest), flat) : {M.header.sized(_, payer, n, ro, False{}) == Done{rows} : Result<&2, &2, String, B.Rows>}
  header(n, ro, payer, rest, List.append(&2, B.Bytes, keys, programs), List.append(&2, Nat, block, ix), rows, enough, p,
    (%Equal.sym(Nat, Nat.sub(count(keys, ro), 0n), count(keys, ro), zero(count(keys, ro))) : {M.accounts(_, rest, [payer]) == Done{M.Accounts{List.append(&2, B.Bytes, keys, programs), List.append(&2, Nat, block, ix)}} : Result<&2, &2, String, M.Accounts>}; got), pay)