import Base
import ./durable.bend as D
import ./build.bend as B
import ./message.bend as M
import ./shape.bend as H
import ./token.bend as T
import ./policy.bend as P
import ./intent.bend as I
import ./octets-proof.bend as E
import ./build-proof.bend as K
import ./PROOF.bend as Z
import ./native-accounts-proof.bend as N
import ../amount-word.bend as W
import bend-kit-int@0.2.0.0/int.bend as Int

def width(key: B.Bytes) -> Data: {List.length(&2, Nat, key) == 32n : Nat}
def eight(le: B.Bytes) -> Data: {List.length(&2, Nat, le) == 8n : Nat}

def widths(payer: B.Bytes, account: B.Bytes, value: B.Bytes, payment: D.Payment) -> Data:
  match payment:
    case D.Sol{to, le}: +Sigma<N.sized([payer, account, value, to]), _ => eight(le)>
    case D.Spl{src, dst, mint, owner, le, _, _}: +Sigma<N.sized([payer, account, value, src, dst, mint, owner]), _ => eight(le)>

def suffix(+has: Bool, +value: B.Bytes, +ix: B.Bytes, v: width(value)) ->
    {List.drop(&2, Nat, B.accounts(Bool.pick(B.Keys, has, [H.compute(), value], [value]), ix), Nat.mul(1n+Bool.pick(Nat, has, 1n, 0n), 32n)) == ix : B.Bytes}:
  match has:
    case True{}: K.drop(value, ix, v)
    case False{}: K.drop(value, ix, v)

def skip32(+x: B.Bytes, +y: B.Bytes, +n: Nat, size: width(x)) ->
    {List.drop(&2, Nat, List.append(&2, Nat, x, y), 32n+n) == List.drop(&2, Nat, y, n) : B.Bytes}:
  %size : {List.drop(&2, Nat, List.append(&2, Nat, x, y), Nat.add(_, n)) == List.drop(&2, Nat, y, n) : B.Bytes}
  E.skip(x, y, n)

def cut(+keys: B.Keys, +end: B.Bytes, +ix: B.Bytes, +n: Nat, h: N.sized(keys), last: {List.drop(&2, Nat, end, Nat.mul(1n+n, 32n)) == ix : B.Bytes}) ->
    {List.drop(&2, Nat, B.accounts(keys, end), Nat.mul(1n+Nat.add(List.length(&2, B.Bytes, keys), n), 32n)) == ix : B.Bytes}:
  match keys:
    case Nil{}: last
    case +k <> +ks:
      (w, rest) = h
      +xs = B.accounts(ks, end)
      +offset = Nat.mul(1n+Nat.add(List.length(&2, B.Bytes, ks), n), 32n)
      %Equal.sym(B.Bytes, List.drop(&2, Nat, List.append(&2, Nat, k, xs), 32n+offset), List.drop(&2, Nat, xs, offset), skip32(k, xs, offset, w)) : {_ == ix : B.Bytes}
      cut(ks, end, ix, n, rest, last)

def recovered(+b: H.Budget, +xs: B.Bytes, +rest: B.Bytes) -> Type:
  {H.budget(xs) == b : H.Budget} & {D.skip(b, xs) == rest : B.Bytes}

def limited(+i: Nat, +limit: B.Bytes, +tail: B.Bytes) -> Type:
  recovered(H.Limit{W.from_le(4n, limit)}, i <> 0n <> 5n <> 2n <> List.append(&2, Nat, limit, tail), tail)

def priced(+i: Nat, +limit: B.Bytes, +rate: B.Bytes, +tail: B.Bytes) -> Type:
  recovered(H.Priced{W.from_le(4n, limit), W.from_le(8n, rate)}, i <> 0n <> 5n <> 2n <> List.append(&2, Nat, limit, i <> 0n <> 9n <> 3n <> List.append(&2, Nat, rate, tail)), tail)

def limit_exact(+i: Nat, +pid: Nat, +k: Nat, +xs: B.Bytes, +units: Word(32n), +raw: B.Bytes,
    left: {List.length(&2, Nat, raw) == 4n : Nat} & {W.from_le(4n, raw) == units : Word(32n)}) ->
    recovered(H.Limit{units}, i <> 0n <> 5n <> 2n <> List.append(&2, Nat, raw, pid <> (1n+k) <> xs), pid <> (1n+k) <> xs):
  (w, eq) = left
  +tail : B.Bytes = pid <> (1n+k) <> xs
  %eq : recovered(H.Limit{_}, i <> 0n <> 5n <> 2n <> List.append(&2, Nat, raw, tail), tail)
  E.fixed(4n, raw, ys => limited(i, ys, tail), w, +a => +c => +d => +e => ({==}, {==}))

def price_exact(+i: Nat, +tail: B.Bytes, +units: Word(32n), +price: Word(64n), +raw: B.Bytes, +rate: B.Bytes,
    left: {List.length(&2, Nat, raw) == 4n : Nat} & {W.from_le(4n, raw) == units : Word(32n)},
    right: eight(rate) & {W.from_le(8n, rate) == price : Word(64n)}) ->
    recovered(H.Priced{units, price}, i <> 0n <> 5n <> 2n <> List.append(&2, Nat, raw, i <> 0n <> 9n <> 3n <> List.append(&2, Nat, rate, tail)), tail):
  (w, eq) = left
  (r, rate_eq) = right
  +body : B.Bytes = i <> 0n <> 5n <> 2n <> List.append(&2, Nat, raw, i <> 0n <> 9n <> 3n <> List.append(&2, Nat, rate, tail))
  %eq : recovered(H.Priced{_, price}, body, tail)
  %rate_eq : recovered(H.Priced{W.from_le(4n, raw), _}, body, tail)
  E.fixed(4n, raw, ys => priced(i, ys, rate, tail), w, +a => +c => +d => +e =>
    E.fixed(8n, rate, zs => priced(i, [a,c,d,e], zs, tail), r, +f => +g => +h => +j => +l => +m => +n => +o => ({==}, Z.append.drop([], tail))))

def budget(+b: H.Budget, +i: Nat, +pid: Nat, +k: Nat, +xs: B.Bytes) ->
    recovered(b, H.instructions(b, i, pid <> (1n+k) <> xs), pid <> (1n+k) <> xs):
  match b:
    case H.Default{}: ({==}, {==})
    case H.Limit{+units}: limit_exact(i, pid, k, xs, units, List.reverse(&2, Nat, W.octets(4n, units, [])), E.little_endian(4n, units))
    case H.Priced{+units, +price}:
      price_exact(i, pid <> (1n+k) <> xs, units, price, List.reverse(&2, Nat, W.octets(4n, units, [])), B.little(Int.U64{price}), E.little_endian(4n, units), E.little_endian(8n, price))


def result(+msg: B.Bytes, +ix: B.Bytes, +p: D.Payment, +b: H.Budget) -> Type:
  +xs = List.drop(&2, Nat, ix, 11n)
  {D.marked(ix) == True{} : Bool} & {H.budget(xs) == b : H.Budget} & {D.read(D.accounts(p), msg, D.skip(b, xs)) == p : D.Payment}

def parsed(+msg: B.Bytes, p: D.Payment, b: H.Budget) -> Type:
  result(msg, D.body(msg), p, b)

def frame(+keys: B.Keys, +writable: Nat, +program: Nat, +value: B.Bytes, +c: H.Creation, +b: H.Budget, +transfer: B.Bytes, +p: D.Payment,
    sizes: N.sized(keys), v: width(value),
    back: recovered(b, H.instructions(b, List.length(&2, B.Bytes, keys), D.create(c, transfer)), D.create(c, transfer)),
    payment: {D.read(D.accounts(p), D.frame(keys, writable, program, value, c, b, transfer), D.create(c, transfer)) == p : D.Payment}) ->
    parsed(D.frame(keys, writable, program, value, c, b, transfer), p, b):
  (decoded, skip) = back
  +msg = D.frame(keys, writable, program, value, c, b, transfer)
  +xs = H.instructions(b, List.length(&2, B.Bytes, keys), D.create(c, transfer))
  +count = Nat.add(H.count(b), Bool.pick(Nat, H.creates(c), 3n, 2n))
  +ix : B.Bytes = count <> program <> 3n <> 1n <> (1n+program) <> 0n <> 4n <> 4n <> 0n <> 0n <> 0n <> xs
  +has = Nat.is_lt(0n, H.count(b))
  +end = B.accounts(Bool.pick(B.Keys, has, [H.compute(), value], [value]), ix)
  +n = Bool.pick(Nat, has, 1n, 0n)
  body : {D.body(msg) == ix : B.Bytes} = cut(keys, end, ix, n, sizes, suffix(has, value, ix, v))
  %Equal.sym(B.Bytes, D.body(msg), ix, body) : result(msg, _, p, b)
  %Equal.sym(B.Bytes, List.drop(&2, Nat, xs, 0n), xs, Z.append.drop([], xs)) :
    {True{} == True{} : Bool} & {H.budget(_) == b : H.Budget} & {D.read(D.accounts(p), msg, D.skip(b, _)) == p : D.Payment}
  ({==}, (decoded, (%Equal.sym(B.Bytes, D.skip(b, xs), D.create(c, transfer), skip) : {D.read(D.accounts(p), msg, _) == p : D.Payment}; payment)))

def key(+before: B.Keys, +k: B.Bytes, +tail: B.Bytes, h: N.sized(before), size: width(k)) ->
    {T.key(B.accounts(before, List.append(&2, Nat, k, tail)), Nat.mul(List.length(&2, B.Bytes, before), 32n)) == k : B.Bytes}:
  match before:
    case Nil{}: E.first(k, tail, size)
    case +x <> +xs:
      (w, rest) = h
      +data = B.accounts(xs, List.append(&2, Nat, k, tail))
      +n = Nat.mul(List.length(&2, B.Bytes, xs), 32n)
      Equal.trans(B.Bytes, T.key(List.append(&2, Nat, x, data), 32n+n), T.key(data, n), k, E.key(x, data, n, w), key(xs, k, tail, rest, size))

def native_read(+msg: B.Bytes, +to: B.Bytes, +le: B.Bytes, key: {T.key(msg, 68n) == to : B.Bytes}, w: eight(le)) ->
    {D.read(P.Sol{}, msg, I.transfer.bytes(3n, 2n, le, [])) == D.Sol{to, le} : D.Payment}:
  %key : {D.read(P.Sol{}, msg, I.transfer.bytes(3n, 2n, le, [])) == D.Sol{_, le} : D.Payment}
  E.fixed(8n, le, ys => {D.read(P.Sol{}, msg, I.transfer.bytes(3n, 2n, ys, [])) == D.Sol{T.key(msg, 68n), ys} : D.Payment}, w,
    +a => +b => +c => +d => +e => +f => +g => +h => {==})

def native(+payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +to: B.Bytes, +le: B.Bytes, +b: H.Budget, +h: widths(payer, account, value, D.Sol{to, le})) ->
    parsed(D.message(payer, account, value, D.Sol{to, le}, b), D.Sol{to, le}, b):
  ((p, (a, (v, (d, _)))), u) = h
  +msg = D.message(payer, account, value, D.Sol{to, le}, b)
  +send = I.transfer.bytes(3n, 2n, le, [])
  +ix : B.Bytes = Nat.add(H.count(b), 2n) <> 3n <> 3n <> 1n <> 4n <> 0n <> 4n <> 4n <> 0n <> 0n <> 0n <> H.instructions(b, 5n, send)
  +tail = B.accounts([D.system(), D.sysvar()], B.accounts(Bool.pick(B.Keys, Nat.is_lt(0n, H.count(b)), [H.compute(), value], [value]), ix))
  frame([payer, account, to, D.system(), D.sysvar()], 3n, 3n, value, H.Existing{}, b, send, D.Sol{to, le}, (p, (a, (d, ({==}, ({==}, Unit{}))))), v,
    budget(b, 5n, 3n, 1n, List.drop(&2, Nat, send, 2n)), native_read(msg, to, le, key([payer, account], to, tail, (p, (a, Unit{})), d), u))

def send(le: B.Bytes, decimals: Nat) -> B.Bytes:
  6n <> 4n <> 2n <> 4n <> 3n <> 0n <> 10n <> 12n <> List.append(&2, Nat, le, [decimals])

def token_budget(+b: H.Budget, +i: Nat, +c: H.Creation, +le: B.Bytes, +n: Nat) ->
    recovered(b, H.instructions(b, i, D.create(c, send(le, n))), D.create(c, send(le, n))):
  match c:
    case H.Existing{}: budget(b, i, 6n, 3n, List.drop(&2, Nat, send(le, n), 2n))
    case H.Create{}: budget(b, i, 9n, 5n, List.drop(&2, Nat, D.create(H.Create{}, send(le, n)), 2n))
    case H.Idempotent{}: budget(b, i, 9n, 5n, List.drop(&2, Nat, D.create(H.Idempotent{}, send(le, n)), 2n))

def token_fields(+msg: B.Bytes, +src: B.Bytes, +dst: B.Bytes, +le: B.Bytes, +n: Nat, +c: H.Creation) -> Type:
  {D.read(P.Spl{src, dst}, msg, D.create(c, send(le, n))) == D.Spl{src, dst, D.mint(msg), D.owner(msg), le, n, c} : D.Payment}

def token_data(+msg: B.Bytes, +src: B.Bytes, +dst: B.Bytes, +le: B.Bytes, +n: Nat, +c: H.Creation, u: eight(le)) ->
    token_fields(msg, src, dst, le, n, c):
  match c:
    case H.Existing{}: E.fixed(8n, le, ys => token_fields(msg, src, dst, ys, n, H.Existing{}), u, +a => +b => +d => +e => +f => +g => +h => +i => {==})
    case H.Create{}: E.fixed(8n, le, ys => token_fields(msg, src, dst, ys, n, H.Create{}), u, +a => +b => +d => +e => +f => +g => +h => +i => {==})
    case H.Idempotent{}: E.fixed(8n, le, ys => token_fields(msg, src, dst, ys, n, H.Idempotent{}), u, +a => +b => +d => +e => +f => +g => +h => +i => {==})

def token_read(+msg: B.Bytes, +src: B.Bytes, +dst: B.Bytes, +mint: B.Bytes, +owner: B.Bytes, +le: B.Bytes, +n: Nat, +c: H.Creation, u: eight(le),
    m: {D.mint(msg) == mint : B.Bytes}, o: {D.owner(msg) == owner : B.Bytes}) ->
    {D.read(P.Spl{src, dst}, msg, D.create(c, send(le, n))) == D.Spl{src, dst, mint, owner, le, n, c} : D.Payment}:
  %m : {D.read(P.Spl{src, dst}, msg, D.create(c, send(le, n))) == D.Spl{src, dst, _, owner, le, n, c} : D.Payment}
  %o : {D.read(P.Spl{src, dst}, msg, D.create(c, send(le, n))) == D.Spl{src, dst, D.mint(msg), _, le, n, c} : D.Payment}
  token_data(msg, src, dst, le, n, c, u)

def programs(+has: Bool) -> N.sized(T.program() <> D.system() <> D.sysvar() <> Bool.pick(B.Keys, has, [H.associated()], [])):
  match has:
    case True{}: ({==}, ({==}, ({==}, ({==}, Unit{}))))
    case False{}: ({==}, ({==}, ({==}, Unit{})))

def token(+payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +src: B.Bytes, +dst: B.Bytes, +mint: B.Bytes, +owner: B.Bytes,
    +le: B.Bytes, +n: Nat, +c: H.Creation, +b: H.Budget, +h: widths(payer, account, value, D.Spl{src, dst, mint, owner, le, n, c})) ->
    parsed(D.message(payer, account, value, D.Spl{src, dst, mint, owner, le, n, c}, b), D.Spl{src, dst, mint, owner, le, n, c}, b):
  ((p, (a, (v, (s, (d, (m, (o, _))))))), u) = h
  +pay : D.Payment = D.Spl{src, dst, mint, owner, le, n, c}
  +msg = D.message(payer, account, value, pay, b)
  +progs : B.Keys = T.program() <> D.system() <> D.sysvar() <> Bool.pick(B.Keys, H.creates(c), [H.associated()], [])
  +keys : B.Keys = payer <> account <> src <> dst <> mint <> owner <> progs
  +i = List.length(&2, B.Bytes, keys)
  +count = Nat.add(H.count(b), Bool.pick(Nat, H.creates(c), 3n, 2n))
  +ix : B.Bytes = count <> 7n <> 3n <> 1n <> 8n <> 0n <> 4n <> 4n <> 0n <> 0n <> 0n <> H.instructions(b, i, D.create(c, send(le, n)))
  +tail = B.accounts(progs, B.accounts(Bool.pick(B.Keys, Nat.is_lt(0n, H.count(b)), [H.compute(), value], [value]), ix))
  frame(keys, 4n, 7n, value, c, b, send(le, n), pay, (p, (a, (s, (d, (m, (o, programs(H.creates(c)))))))), v,
    token_budget(b, i, c, le, n), token_read(msg, src, dst, mint, owner, le, n, c, u,
      key([payer, account, src, dst], mint, List.append(&2, Nat, owner, tail), (p, (a, (s, (d, Unit{})))), m),
      key([payer, account, src, dst, mint], owner, tail, (p, (a, (s, (d, (m, Unit{}))))), o)))

def recover(+payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +p: D.Payment, +b: H.Budget, h: widths(payer, account, value, p)) ->
    parsed(D.message(payer, account, value, p, b), p, b):
  match p:
    case D.Sol{to, le}: native(payer, account, value, to, le, b, h)
    case D.Spl{src, dst, mint, owner, le, n, c}: token(payer, account, value, src, dst, mint, owner, le, n, c, b, h)
