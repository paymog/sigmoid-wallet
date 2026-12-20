import Base
import ./suffix-proof.bend as S
import ./build-proof.bend as K
import ./shape.bend as H
import ./build.bend as B
import ./policy.bend as P
import ./token.bend as T
import ./message.bend as M
import ./returned-proof.bend as R
import ./octets-proof.bend as E
import ./invoice-proof.bend as Fee

def projections(+data: B.Bytes, mint: B.Bytes, owner: B.Bytes) -> Type:
  {T.key(data, 96n) == mint : B.Bytes} & {T.key(data, 128n) == owner : B.Bytes}

def keys(+payer: B.Bytes, +source: B.Bytes, +dest: B.Bytes, +mint: B.Bytes, +owner: B.Bytes, +tail: B.Bytes,
    +p: {List.length(&2, Nat, payer) == 32n : Nat}, +s: {List.length(&2, Nat, source) == 32n : Nat},
    +d: {List.length(&2, Nat, dest) == 32n : Nat}, +m: {List.length(&2, Nat, mint) == 32n : Nat}, o: {List.length(&2, Nat, owner) == 32n : Nat}) ->
    projections(List.append(&2, Nat, payer, List.append(&2, Nat, source, List.append(&2, Nat, dest, List.append(&2, Nat, mint, List.append(&2, Nat, owner, tail))))), mint, owner):
  +a = List.append(&2, Nat, owner, tail)
  +b = List.append(&2, Nat, mint, a)
  +c = List.append(&2, Nat, dest, b)
  +e = List.append(&2, Nat, source, c)
  ((%Equal.sym(B.Bytes, T.key(List.append(&2, Nat, payer, e), 96n), T.key(e, 64n), E.key(payer, e, 64n, p)) : {_ == mint : B.Bytes}
    %Equal.sym(B.Bytes, T.key(e, 64n), T.key(c, 32n), E.key(source, c, 32n, s)) : {_ == mint : B.Bytes}
    %Equal.sym(B.Bytes, T.key(c, 32n), T.key(b, 0n), E.key(dest, b, 0n, d)) : {_ == mint : B.Bytes}
    E.first(mint, a, m)),
   (%Equal.sym(B.Bytes, T.key(List.append(&2, Nat, payer, e), 128n), T.key(e, 96n), E.key(payer, e, 96n, p)) : {_ == owner : B.Bytes}
    %Equal.sym(B.Bytes, T.key(e, 96n), T.key(c, 64n), E.key(source, c, 64n, s)) : {_ == owner : B.Bytes}
    %Equal.sym(B.Bytes, T.key(c, 64n), T.key(b, 32n), E.key(dest, b, 32n, d)) : {_ == owner : B.Bytes}
    %Equal.sym(B.Bytes, T.key(b, 32n), T.key(a, 0n), E.key(mint, a, 0n, m)) : {_ == owner : B.Bytes}
    E.first(owner, tail, o)))

def intended(+net: String, payer: B.Bytes, +t: T.Transfer, fees: H.Fees, result: P.Decision) -> Type:
  Fee.accepts(net ++ ":spl", cost => P.spl(net, M.address(payer), t, cost), P.TokenLines{t}, result, Some{fees})

def checked(+net: String, +payer: B.Bytes, +t: T.Transfer, +c: H.Creation, +b: H.Budget, +fees: H.Fees,
    paid: {H.fees(c, b) == Some{fees} : Maybe<&2, H.Fees>}) ->
    intended(net, payer, t, fees, P.verified(M.same(H.token_message(t, c, b), H.token_message(t, c, b)), net, payer, t, c, b)):
  +raw = H.token_message(t, c, b)
  %Equal.sym(Bool, M.same(raw, raw), True{}, R.refl(raw)) : intended(net, payer, t, fees, P.verified(_, net, payer, t, c, b))
  Fee.finish(net ++ ":spl", cost => P.spl(net, M.address(payer), t, cost), P.TokenLines{t}, c, b, fees, paid)

def agree(+net: String, +payer: B.Bytes, +t: T.Transfer, +actual: T.Transfer, +c: H.Creation, +b: H.Budget, +fees: H.Fees, +raw: B.Bytes,
    same: {raw == H.token_message(t, c, b) : B.Bytes}, equal: {actual == t : T.Transfer},
    paid: {H.fees(c, b) == Some{fees} : Maybe<&2, H.Fees>}) ->
    intended(net, payer, t, fees, P.verified(M.same(raw, H.token_message(actual, c, b)), net, payer, actual, c, b)):
  %Equal.sym(B.Bytes, raw, H.token_message(t, c, b), same) : intended(net, payer, t, fees, P.verified(M.same(_, H.token_message(actual, c, b)), net, payer, actual, c, b))
  %Equal.sym(T.Transfer, actual, t, equal) : intended(net, payer, t, fees, P.verified(M.same(H.token_message(t, c, b), H.token_message(_, c, b)), net, payer, _, c, b))
  checked(net, payer, t, c, b, fees, paid)

def decoded(+net: String, +payer: B.Bytes, +source: B.Bytes, +dest: B.Bytes, +mint: B.Bytes, +owner: B.Bytes,
    +block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +b: H.Budget, +fees: H.Fees, +raw: B.Bytes,
    same: {raw == H.token_message(T.Checked{payer, source, dest, mint, owner, block, units, decimals}, c, b) : B.Bytes},
    projections: {H.mint(raw) == mint : B.Bytes} & {H.owner(raw) == owner : B.Bytes},
    paid: {H.fees(c, b) == Some{fees} : Maybe<&2, H.Fees>}) ->
    intended(net, payer, T.Checked{payer, source, dest, mint, owner, block, units, decimals}, fees,
      P.token(Done{H.Fields{block, units, decimals, c, b}}, net, raw, payer, source, dest)):
  (mint_ok, owner_ok) = projections
  +t : T.Transfer = T.Checked{payer, source, dest, mint, owner, block, units, decimals}
  +actual : T.Transfer = T.Checked{payer, source, dest, H.mint(raw), H.owner(raw), block, units, decimals}
  eq : {actual == t : T.Transfer} =
    (%mint_ok : {actual == T.Checked{payer, source, dest, _, owner, block, units, decimals} : T.Transfer}
     %owner_ok : {actual == T.Checked{payer, source, dest, H.mint(raw), _, block, units, decimals} : T.Transfer}
     {==})
  agree(net, payer, t, actual, c, b, fees, raw, same, eq, paid)

def token_keys(+raw: B.Bytes, mint: B.Bytes, owner: B.Bytes) -> Type:
  {H.mint(raw) == mint : B.Bytes} & {H.owner(raw) == owner : B.Bytes}

def skip32(+x: B.Bytes, +y: B.Bytes, +n: Nat, width: {List.length(&2, Nat, x) == 32n : Nat}) ->
    {List.drop(&2, Nat, List.append(&2, Nat, x, y), 32n+n) == List.drop(&2, Nat, y, n) : B.Bytes}:
  %width : {List.drop(&2, Nat, List.append(&2, Nat, x, y), Nat.add(_, n)) == List.drop(&2, Nat, y, n) : B.Bytes}
  E.skip(x, y, n)

def drop(+payer: B.Bytes, +source: B.Bytes, +dest: B.Bytes, +mint: B.Bytes, +owner: B.Bytes, +tail: B.Bytes,
    p: {List.length(&2, Nat, payer) == 32n : Nat}, s: {List.length(&2, Nat, source) == 32n : Nat},
    d: {List.length(&2, Nat, dest) == 32n : Nat}, m: {List.length(&2, Nat, mint) == 32n : Nat}, o: {List.length(&2, Nat, owner) == 32n : Nat}) ->
    {List.drop(&2, Nat, List.append(&2, Nat, payer, List.append(&2, Nat, source, List.append(&2, Nat, dest, List.append(&2, Nat, mint, List.append(&2, Nat, owner, tail))))), 160n) == tail : B.Bytes}:
  +a = List.append(&2, Nat, owner, tail)
  +b = List.append(&2, Nat, mint, a)
  +c = List.append(&2, Nat, dest, b)
  +e = List.append(&2, Nat, source, c)
  %Equal.sym(B.Bytes, List.drop(&2, Nat, List.append(&2, Nat, payer, e), 160n), List.drop(&2, Nat, e, 128n), skip32(payer, e, 128n, p)) : {_ == tail : B.Bytes}
  %Equal.sym(B.Bytes, List.drop(&2, Nat, e, 128n), List.drop(&2, Nat, c, 96n), skip32(source, c, 96n, s)) : {_ == tail : B.Bytes}
  %Equal.sym(B.Bytes, List.drop(&2, Nat, c, 96n), List.drop(&2, Nat, b, 64n), skip32(dest, b, 64n, d)) : {_ == tail : B.Bytes}
  %Equal.sym(B.Bytes, List.drop(&2, Nat, b, 64n), List.drop(&2, Nat, a, 32n), skip32(mint, a, 32n, m)) : {_ == tail : B.Bytes}
  K.drop(owner, tail, o)

def restored(+raw: B.Bytes, +payer: B.Bytes, +owner: B.Bytes, +block: B.Bytes, +units: B.Bytes, +decimals: Nat, +c: H.Creation, +b: H.Budget,
    owner_ok: {H.owner(raw) == owner : B.Bytes}, count: {List.get(&2, Nat, raw, 3n) == Some{S.size(c, b)} : Maybe<&2, Nat>},
    tail: {List.drop(&2, Nat, raw, 164n) == S.wire(block, units, decimals, c, b) : B.Bytes},
    h: {List.length(&2, Nat, block) == 32n : Nat}, u: {List.length(&2, Nat, units) == 8n : Nat}, permit: S.wallet(b),
    valid: {H.validate(payer, owner, units, block, decimals, c, b) == Done{H.Fields{block, units, decimals, c, b}} : Result<&2, &2, String, H.Fields>}) ->
    {H.fields(raw, payer) == Done{H.Fields{block, units, decimals, c, b}} : Result<&2, &2, String, H.Fields>}:
  +xs = List.drop(&2, Nat, raw, 164n)
  +result : H.Fields = H.Fields{block, units, decimals, c, b}
  %Equal.sym(B.Bytes, H.owner(raw), owner, owner_ok) :
    {H.checked(H.suffix(xs, List.get(&2, Nat, raw, 3n), List.length(&2, Nat, xs)), payer, _) == Done{result} : Result<&2, &2, String, H.Fields>}
  %Equal.sym(Maybe<&2, Nat>, List.get(&2, Nat, raw, 3n), Some{S.size(c, b)}, count) :
    {H.checked(H.suffix(xs, _, List.length(&2, Nat, xs)), payer, owner) == Done{result} : Result<&2, &2, String, H.Fields>}
  +wire = S.wire(block, units, decimals, c, b)
  %Equal.sym(B.Bytes, xs, wire, tail) :
    {H.checked(H.suffix(_, Some{S.size(c, b)}, List.length(&2, Nat, _)), payer, owner) == Done{result} : Result<&2, &2, String, H.Fields>}
  %Equal.sym(Result<&2, &2, String, H.Fields>, H.suffix(wire, Some{S.size(c, b)}, List.length(&2, Nat, wire)), Done{result}, S.suffix(block, units, decimals, c, b, h, u, permit)) :
    {H.checked(_, payer, owner) == Done{result} : Result<&2, &2, String, H.Fields>}
  valid

# validate checks the original owner, amount and classic program, not the serialized message.
law prepared_token:
  for +net: String
  for +payer: B.Bytes
  for +source: B.Bytes
  for +dest: B.Bytes
  for +mint: B.Bytes
  for +owner: B.Bytes
  for +block: B.Bytes
  for +units: B.Bytes
  for +decimals: Nat
  for +c: H.Creation
  for +b: H.Budget
  for +fees: H.Fees
  for +p: {List.length(&2, Nat, payer) == 32n : Nat}
  for +s: {List.length(&2, Nat, source) == 32n : Nat}
  for +d: {List.length(&2, Nat, dest) == 32n : Nat}
  for +m: {List.length(&2, Nat, mint) == 32n : Nat}
  for +o: {List.length(&2, Nat, owner) == 32n : Nat}
  for paid: {H.fees(c, b) == Some{fees} : Maybe<&2, H.Fees>}
  for +raw: B.Bytes
  for +built: {raw == H.token_message(T.Checked{payer, source, dest, mint, owner, block, units, decimals}, c, b) : B.Bytes}
  for h: {List.length(&2, Nat, block) == 32n : Nat}
  for u: {List.length(&2, Nat, units) == 8n : Nat}
  for permit: S.wallet(b)
  for valid: {H.validate(payer, owner, units, block, decimals, c, b) == Done{H.Fields{block, units, decimals, c, b}} : Result<&2, &2, String, H.Fields>}
  intended(net, payer, T.Checked{payer, source, dest, mint, owner, block, units, decimals}, fees,
    P.decide(P.Spl{source, dest}, net, raw, payer))

def prepared_token(net, payer, source, dest, mint, owner, block, units, decimals, c, b, fees, p, s, d, m, o, paid, raw, built, h, u, permit, valid):
  +t : T.Transfer = T.Checked{payer, source, dest, mint, owner, block, units, decimals}
  +tail = S.wire(block, units, decimals, c, b)
  projection : {H.mint(raw) == mint : B.Bytes} & {H.owner(raw) == owner : B.Bytes} =
    (%Equal.sym(B.Bytes, raw, H.token_message(t, c, b), built) : token_keys(_, mint, owner)
     keys(payer, source, dest, mint, owner, tail, p, s, d, m, o))
  owner_ok : {H.owner(raw) == owner : B.Bytes} =
    (%Equal.sym(B.Bytes, raw, H.token_message(t, c, b), built) : {H.owner(_) == owner : B.Bytes}
     Pair.snd({H.mint(H.token_message(t, c, b)) == mint : B.Bytes}, {H.owner(H.token_message(t, c, b)) == owner : B.Bytes}, keys(payer, source, dest, mint, owner, tail, p, s, d, m, o)))
  count : {List.get(&2, Nat, raw, 3n) == Some{S.size(c, b)} : Maybe<&2, Nat>} =
    (%Equal.sym(B.Bytes, raw, H.token_message(t, c, b), built) : {List.get(&2, Nat, _, 3n) == Some{S.size(c, b)} : Maybe<&2, Nat>}; {==})
  body : {List.drop(&2, Nat, raw, 164n) == tail : B.Bytes} =
    (%Equal.sym(B.Bytes, raw, H.token_message(t, c, b), built) : {List.drop(&2, Nat, _, 164n) == tail : B.Bytes}
     drop(payer, source, dest, mint, owner, tail, p, s, d, m, o))
  suffix = restored(raw, payer, owner, block, units, decimals, c, b, owner_ok, count, body, h, u, permit, valid)
  %Equal.sym(Result<&2, &2, String, H.Fields>, H.fields(raw, payer), Done{H.Fields{block, units, decimals, c, b}}, suffix) :
    intended(net, payer, t, fees, P.token(_, net, raw, payer, source, dest))
  decoded(net, payer, source, dest, mint, owner, block, units, decimals, c, b, fees, raw, built, projection, paid)
