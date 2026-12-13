import Base
import ./address.bend as Address
import ./address-proof.bend as Render
import ./message.bend as M
import ./intent.bend as I
import ./instruction-proof.bend as J
import ./account-proof.bend as A
import ./request-spec.bend as S

def lift(-P: List<&2, M.Transfer> -> Type, -Q: List<&2, M.Transfer> -> Type, result: Result<&2, &2, String, List<&2, M.Transfer>>, proof: S.holds(P, result), f: @-rows: List<&2, M.Transfer> -> P(rows) -> Q(rows)) -> S.holds(Q, result):
  match result:
    case Fail{_}:
      Unit{}
    case Done{rows}:
      f(rows, proof)

def guard(-P: List<&2, M.Transfer> -> Type, +ok: Bool, err: String, run: Unit -> Result<&2, &2, String, List<&2, M.Transfer>>, proof: {ok == True{} : Bool} -> S.holds(P, run(Unit{}))) -> S.holds(P, Result.bind(&2, &2, String, Unit, List<&2, M.Transfer>, M.checked(&2, Unit, ok, err, Unit{}), run)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      proof({==})

def body.complete(+n: Nat, +tail: List<&2, Nat>, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool, +r: Result<&2, &2, String, List<&2, M.Transfer>>, valid: {Bool.and(Nat.is_lt(0n, n), Nat.is_lt(n, 128n)) == True{} : Bool}, exact: I.accepted.instructions(n, tail, keys, writable, v0, r)) -> S.holds(rows => S.body(n <> tail, keys, writable, v0, rows), r):
  match r:
    case Fail{_}:
      Unit{}
    case Done{_}:
      (n, (tail, ({==}, (valid, exact))))

def body.count(+n: Nat, +tail: List<&2, Nat>, +keys: List<&2, List<&2, Nat>>, +writable: Nat, +v0: Bool, valid: {Bool.and(Nat.is_lt(0n, n), Nat.is_lt(n, 128n)) == True{} : Bool}) -> S.holds(rows => S.body(n <> tail, keys, writable, v0, rows), M.instructions(n, tail, keys, writable, v0)):
  body.complete(n, tail, keys, writable, v0, M.instructions(n, tail, keys, writable, v0), valid, J.instructions.exact(n, tail, keys, writable, v0))

def body.exact(+xs: List<&2, Nat>, +keys: List<&2, List<&2, Nat>>, +writable: Nat, +v0: Bool) -> S.holds(rows => S.body(xs, keys, writable, v0, rows), M.body(xs, keys, writable, v0)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{n, tail}:
      guard(rows => S.body(n <> tail, keys, writable, v0, rows), Bool.and(Nat.is_lt(0n, n), Nat.is_lt(n, 128n)), "Invalid Solana instruction count", _ => M.instructions(n, tail, keys, writable, v0), valid => body.count(n, tail, keys, writable, v0, valid))

def hash.exact(+before_hash: List<&2, Nat>, +keys: List<&2, List<&2, Nat>>, +writable: Nat, +v0: Bool, +window: Result<&2, &2, String, M.Span>, shape: A.window(32n, before_hash, window)) -> S.holds(rows => S.after.accounts(before_hash, keys, writable, v0, rows), Result.bind(&2, &2, String, M.Span, List<&2, M.Transfer>, window, x => M.body(M.span.rest(x), keys, writable, v0))):
  match window:
    case Fail{_}:
      Unit{}
    case Done{M.Span{hash, payload}}:
      lift(rows => S.body(payload, keys, writable, v0, rows), rows => S.after.accounts(before_hash, keys, writable, v0, rows), M.body(payload, keys, writable, v0), body.exact(payload, keys, writable, v0), rows => exact => (hash, (payload, (shape, exact))))

def accounts.exact(+rest: List<&2, Nat>, +payer: List<&2, Nat>, +n: Nat, +readonly: Nat, +v0: Bool, +accounts: Result<&2, &2, String, M.Accounts>, shape: A.accounts(Nat.sub(n, 1n), rest, [payer], accounts)) -> S.holds(rows => S.after.payer(rest, payer, n, readonly, v0, rows), Result.bind(&2, &2, String, M.Accounts, List<&2, M.Transfer>, accounts, x => M.account.tail(x, payer, Nat.sub(n, readonly), v0))):
  match accounts:
    case Fail{_}:
      Unit{}
    case Done{M.Accounts{keys, before_hash}}:
      lift(rows => S.after.accounts(before_hash, payer <> keys, Nat.sub(n, readonly), v0, rows), rows => S.after.payer(rest, payer, n, readonly, v0, rows), M.account.tail(M.Accounts{keys, before_hash}, payer, Nat.sub(n, readonly), v0), hash.exact(before_hash, payer <> keys, Nat.sub(n, readonly), v0, M.window(32n, before_hash), A.window.exact(32n, before_hash)), rows => exact => (keys, (before_hash, (shape, exact))))

def payer.exact(+xs: List<&2, Nat>, +payer: List<&2, Nat>, +first: List<&2, Nat>, +rest: List<&2, Nat>, +n: Nat, +readonly: Nat, +v0: Bool, shape: A.span(32n, xs, first, rest), equal: {M.same(first, payer) == True{} : Bool}) -> S.holds(rows => S.fields(xs, payer, n, readonly, v0, rows), Result.bind(&2, &2, String, M.Accounts, List<&2, M.Transfer>, M.accounts(Nat.sub(n, 1n), rest, [first]), x => M.account.tail(x, first, Nat.sub(n, readonly), v0))):
  lift(rows => S.after.payer(rest, first, n, readonly, v0, rows), rows => S.fields(xs, payer, n, readonly, v0, rows), Result.bind(&2, &2, String, M.Accounts, List<&2, M.Transfer>, M.accounts(Nat.sub(n, 1n), rest, [first]), x => M.account.tail(x, first, Nat.sub(n, readonly), v0)), accounts.exact(rest, first, n, readonly, v0, M.accounts(Nat.sub(n, 1n), rest, [first]), A.accounts.exact(Nat.sub(n, 1n), rest, [first])), rows => exact => (%J.lists.equal(first, payer, equal) : S.fields(xs, _, n, readonly, v0, rows); (rest, (shape, exact))))

def fields.exact(+xs: List<&2, Nat>, +payer: List<&2, Nat>, +n: Nat, +readonly: Nat, +v0: Bool, +window: Result<&2, &2, String, M.Span>, shape: A.window(32n, xs, window)) -> S.holds(rows => S.fields(xs, payer, n, readonly, v0, rows), Result.bind(&2, &2, String, M.Span, List<&2, M.Transfer>, window, +x => (do Result<&2, &2, String, List<&2, M.Transfer>>:
  +first : List<&2, Nat> = M.span.prefix(x)
  _: Unit <- M.checked(&2, Unit, M.same(first, payer), "Solana fee payer does not match the derived key", Unit{})
  a : M.Accounts <- M.accounts(Nat.sub(n, 1n), M.span.rest(x), [first])
  M.account.tail(a, first, Nat.sub(n, readonly), v0)))):
  match window:
    case Fail{_}:
      Unit{}
    case Done{M.Span{first, rest}}:
      guard(rows => S.fields(xs, payer, n, readonly, v0, rows), M.same(first, payer), "Solana fee payer does not match the derived key", _ => Result.bind(&2, &2, String, M.Accounts, List<&2, M.Transfer>, M.accounts(Nat.sub(n, 1n), rest, [first]), x => M.account.tail(x, first, Nat.sub(n, readonly), v0)), equal => payer.exact(xs, payer, first, rest, n, readonly, v0, shape, equal))

def header.fields.exact(+tail: List<&2, Nat>, +payer: List<&2, Nat>, +n: Nat, +readonly: Nat, +v0: Bool) -> S.holds(rows => S.fields(tail, payer, n, readonly, v0, rows), M.header.sized(tail, payer, n, readonly, v0)):
  guard(rows => S.fields(tail, payer, n, readonly, v0, rows), Nat.is_le(Nat.mul(32n, Nat.add(n, 1n)), List.length(&2, Nat, tail)), "Truncated Solana accounts or blockhash", _ => M.header.fields(tail, payer, n, readonly, v0), _ => fields.exact(tail, payer, n, readonly, v0, M.window(32n, tail), A.window.exact(32n, tail)))

def header.checked(+tail: List<&2, Nat>, +payer: List<&2, Nat>, +n: Nat, +readonly: Nat, +v0: Bool, valid: {Bool.and(Nat.is_lt(0n, readonly), Bool.and(Nat.is_lt(readonly, n), Nat.is_lt(n, 128n))) == True{} : Bool}) -> S.holds(rows => S.header(1n <> 0n <> readonly <> n <> tail, payer, v0, rows), M.header.sized(tail, payer, n, readonly, v0)):
  lift(rows => S.fields(tail, payer, n, readonly, v0, rows), rows => S.header(1n <> 0n <> readonly <> n <> tail, payer, v0, rows), M.header.sized(tail, payer, n, readonly, v0), header.fields.exact(tail, payer, n, readonly, v0), rows => exact => (readonly, (n, (tail, ({==}, (valid, exact))))))

def header.exact(+xs: List<&2, Nat>, +payer: List<&2, Nat>, +v0: Bool) -> S.holds(rows => S.header(xs, payer, v0, rows), M.header(xs, payer, v0)):
  match xs:
    case Con{1n, Con{0n, Con{readonly, Con{n, tail}}}}:
      guard(rows => S.header(1n <> 0n <> readonly <> n <> tail, payer, v0, rows), Bool.and(Nat.is_lt(0n, readonly), Bool.and(Nat.is_lt(readonly, n), Nat.is_lt(n, 128n))), "Invalid Solana account header", _ => M.header.sized(tail, payer, n, readonly, v0), valid => header.checked(tail, payer, n, readonly, v0, valid))
    case Nil{}:
      Unit{}
    case Con{0n, _}:
      Unit{}
    case Con{2n+_, _}:
      Unit{}
    case Con{1n, Nil{}}:
      Unit{}
    case Con{1n, Con{1n+_, _}}:
      Unit{}
    case Con{1n, Con{0n, Nil{}}}:
      Unit{}
    case Con{1n, Con{0n, Con{_, Nil{}}}}:
      Unit{}

def parse.version(+tag: Nat, +tail: List<&2, Nat>, +payer: List<&2, Nat>, +v0: Bool, tag_ok: {Nat.is_eq(tag, 128n) == v0 : Bool}) -> S.holds(rows => S.message(tag <> tail, payer, rows), M.parse.version(v0, tag <> tail, tail, payer)):
  match v0:
    case False{}:
      lift(rows => S.header(tag <> tail, payer, False{}, rows), rows => S.message(tag <> tail, payer, rows), M.header(tag <> tail, payer, False{}), header.exact(tag <> tail, payer, False{}), rows => exact => (False{}, (tag <> tail, ({==}, exact))))
    case True{}:
      lift(rows => S.header(tail, payer, True{}, rows), rows => S.message(tag <> tail, payer, rows), M.header(tail, payer, True{}), header.exact(tail, payer, True{}), rows => exact => (True{}, (tail, ((%J.nat.equal(tag, 128n, tag_ok) : {tag <> tail == _ <> tail : List<&2, Nat>}; {==}), exact))))

def parse.exact(+xs: List<&2, Nat>, +payer: List<&2, Nat>) -> S.holds(rows => S.message(xs, payer, rows), M.parse(xs, payer)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{tag, tail}:
      parse.version(tag, tail, payer, Nat.is_eq(tag, 128n), {==})

def lines.ok(+rows: List<&2, M.Transfer>, result: Maybe<&2, List<&2, String>>) -> Type:
  match result:
    case None{}:
      Unit
    case Some{ls}:
      S.rendered(rows, ls)

def lines.cons(+key: List<&2, Nat>, +le: List<&2, Nat>, +rows: List<&2, M.Transfer>, +text: String, +tail: Maybe<&2, List<&2, String>>, key_ok: Render.rendered(key, Some{text}), rest_ok: lines.ok(rows, tail)) -> lines.ok(M.Transfer{key, le} <> rows, M.lines.cons(M.line(text, le), tail)):
  match tail:
    case None{}:
      Unit{}
    case Some{ls}:
      (enc, dec) = key_ok
      (text, (ls, ({==}, (enc, (dec, rest_ok)))))

def lines.next(+key: List<&2, Nat>, +le: List<&2, Nat>, +rows: List<&2, M.Transfer>, +addr: Maybe<&2, String>, key_ok: Render.rendered(key, addr), rest_ok: lines.ok(rows, M.lines(rows))) -> lines.ok(M.Transfer{key, le} <> rows, M.lines.next(addr, le, _ => M.lines(rows))):
  match addr:
    case None{}:
      Unit{}
    case Some{text}:
      lines.cons(key, le, rows, text, M.lines(rows), key_ok, rest_ok)

def lines.exact(+rows: List<&2, M.Transfer>) -> lines.ok(rows, M.lines(rows)):
  match rows:
    case Nil{}:
      {==}
    case Con{M.Transfer{key, le}, tail}:
      lines.next(key, le, tail, Address.render(key), Render.render(key), lines.exact(tail))

def request.lines(+xs: List<&2, Nat>, +payer: List<&2, Nat>, +text: String, +rows: List<&2, M.Transfer>, +ls: Maybe<&2, List<&2, String>>, signer: Render.rendered(payer, Some{text}), render: lines.ok(rows, ls), wire: S.message(xs, payer, rows)) -> S.prepared(xs, payer, M.request.lines(xs, text, ls)):
  match ls:
    case None{}:
      Unit{}
    case Some{_}:
      (enc, dec) = signer
      (rows, ({==}, (enc, (dec, (render, wire)))))

def request.signer(+xs: List<&2, Nat>, +payer: List<&2, Nat>, +rows: List<&2, M.Transfer>, +addr: Maybe<&2, String>, signer: Render.rendered(payer, addr), wire: S.message(xs, payer, rows)) -> S.prepared(xs, payer, M.request.signer(xs, addr, rows)):
  match addr:
    case None{}:
      Unit{}
    case Some{text}:
      request.lines(xs, payer, text, rows, M.lines(rows), signer, lines.exact(rows), wire)

def prepare.result(+xs: List<&2, Nat>, +payer: List<&2, Nat>, +r: Result<&2, &2, String, List<&2, M.Transfer>>, proof: S.holds(rows => S.message(xs, payer, rows), r)) -> S.prepared(xs, payer, Result.bind(&2, &2, String, List<&2, M.Transfer>, M.Request, r, rows => M.request(xs, payer, rows))):
  match r:
    case Fail{_}:
      Unit{}
    case Done{rows}:
      request.signer(xs, payer, rows, Address.render(payer), Render.render(payer), proof)

def prepare.exact(+xs: List<&2, Nat>, +payer: List<&2, Nat>) -> S.prepared(xs, payer, M.prepare(xs, payer)):
  prepare.result(xs, payer, M.parse(xs, payer), parse.exact(xs, payer))
