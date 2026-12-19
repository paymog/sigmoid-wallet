import Base
import ./psbt.bend as W
import ./evidence.bend as E
import ./evidence-proof.bend as H
import ./preflight-proof.bend as PF
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def branch_ok(change: Bool, branch: Nat) -> Type:
  match change:
    case True{}:
      {branch == 1n : Nat}
    case False{}:
      N.lt(branch, 2n)

def child(account: E.Octets, change: Bool, path: E.Octets) -> Type:
  &branch:Nat -> &index:Nat -> {path == Tx.cat(account, [branch, index]) : E.Octets} & branch_ok(change, branch) & N.lt(index, 2147483648n)

def last_two(+path: E.Octets, +change: Bool, +ok: {E.leaf(path, change) == True{} : Bool}) -> child([], change, path):
  match path:
    case Nil{}:
      H.no(child([], change, []), ok)
    case [b]:
      H.no(child([], change, [b]), ok)
    case [+b, +i]:
      match change:
        case True{}:
          (b, (i, ({==}, (N.eq_of_is_eq(b, 1n, B.eq_true_of_and_left(Nat.is_eq(b, 1n), Nat.is_lt(i, 2147483648n), ok)), B.eq_true_of_and_right(Nat.is_eq(b, 1n), Nat.is_lt(i, 2147483648n), ok)))))
        case False{}:
          (b, (i, ({==}, (B.eq_true_of_and_left(Nat.is_lt(b, 2n), Nat.is_lt(i, 2147483648n), ok), B.eq_true_of_and_right(Nat.is_lt(b, 2n), Nat.is_lt(i, 2147483648n), ok)))))
    case b <> i <> x <> xs:
      H.no(child([], change, b <> i <> x <> xs), ok)

def extend(+a: Nat, +rest: E.Octets, +change: Bool, +xs: E.Octets, h: child(rest, change, xs)) -> child(a <> rest, change, a <> xs):
  (+b, (+i, (tail, bounds))) = h
  %Equal.sym(E.Octets, xs, Tx.cat(rest, [b, i]), tail) : child(a <> rest, change, a <> _)
  (b, (i, ({==}, bounds)))

def path_of_under(+account: E.Octets, +path: E.Octets, +change: Bool, +ok: {E.under(account, path, change) == True{} : Bool}) -> child(account, change, path):
  match account:
    case Nil{}:
      last_two(path, change, ok)
    case Con{+a, +rest}:
      match path:
        case Nil{}:
          H.no(child(a <> rest, change, []), ok)
        case Con{+x, +xs}:
          +test = E.under(rest, xs, change)
          eq = N.eq_of_is_eq(a, x, B.eq_true_of_and_left(Nat.is_eq(a, x), test, ok))
          %eq : child(a <> rest, change, _ <> xs)
          extend(a, rest, change, xs, path_of_under(rest, xs, change, B.eq_true_of_and_right(Nat.is_eq(a, x), test, ok)))

# Inputs may spend earlier change. Only a change output requires branch one.
law owned_path:
  for +fp: E.Octets
  for +account: E.Octets
  for +change: Bool
  for +f: E.Octets
  for +path: E.Octets
  for ok: {E.owned(fp, account, change, Some{P.Origin{f, path}}) == True{} : Bool}
  child(account, change, path)

def owned_path(fp, account, change, f, path, ok):
  path_of_under(account, path, change, B.eq_true_of_and_right(P.same(fp, f), E.under(account, path, change), ok))

def leaf_ok(+change: Bool, +b: Nat, +i: Nat, branch: branch_ok(change, b), index: N.lt(i, 2147483648n)) -> {E.leaf([b, i], change) == True{} : Bool}:
  match change:
    case True{}:
      %Equal.sym(Nat, b, 1n, branch) : {E.leaf([_, i], True{}) == True{} : Bool}
      index
    case False{}:
      H.both(Nat.is_lt(b, 2n), Nat.is_lt(i, 2147483648n), branch, index)

def prefix(+account: E.Octets, +rest: E.Octets, +change: Bool, ok: {E.leaf(rest, change) == True{} : Bool}) -> {E.under(account, Tx.cat(account, rest), change) == True{} : Bool}:
  match account:
    case Nil{}:
      ok
    case Con{+a, +tail}:
      H.both(Nat.is_eq(a, a), E.under(tail, Tx.cat(tail, rest), change), N.is_eq_refl(a), prefix(tail, rest, change, ok))

def decoded(+fp: E.Octets, +account: E.Octets, +change: Bool, raw: E.Octets) -> Type:
  &path:E.Octets -> {P.origin.read(raw) == Some{P.Origin{fp, path}} : Maybe<&2, P.Origin>} & child(account, change, path)

def key_owned(+fp: E.Octets, +account: E.Octets, +change: Bool, +raw: E.Octets, h: decoded(fp, account, change, raw)) -> {E.owned(fp, account, change, P.origin.read(raw)) == True{} : Bool}:
  (+path, (read, (+b, (+i, (eq, (branch, index)))))) = h
  %Equal.sym(Maybe<&2, P.Origin>, P.origin.read(raw), Some{P.Origin{fp, path}}, read) : {E.owned(fp, account, change, _) == True{} : Bool}
  %Equal.sym(E.Octets, path, Tx.cat(account, [b, i]), eq) : {E.owned(fp, account, change, Some{P.Origin{fp, _}}) == True{} : Bool}
  H.both(P.same(fp, fp), E.under(account, Tx.cat(account, [b, i]), change), PF.refl(fp), prefix(account, [b, i], change, leaf_ok(change, b, i, branch, index)))

def single_key(fp: E.Octets, account: E.Octets, change: Bool, key: W.Key) -> Type:
  match key:
    case W.OriginKey{_, _, raw, _, Nil{}, Nil{}}:
      decoded(fp, account, change, raw)
    case _:
      Empty

def plain(+fp: E.Octets, +account: E.Octets, +change: Bool, pub: E.Octets, +o: Maybe<&2, P.Origin>, h: {E.owned(fp, account, change, o) == True{} : Bool}) -> {E.owned(fp, account, change, E.single(P.derivation.of(pub, o, []), [])) == True{} : Bool}:
  match o:
    case None{}:
      h
    case Some{x}:
      h

def taproot(+fp: E.Octets, +account: E.Octets, +change: Bool, pub: E.Octets, +o: Maybe<&2, P.Origin>, h: {E.owned(fp, account, change, o) == True{} : Bool}) -> {E.owned(fp, account, change, E.single([], P.tap.of(pub, [], o, []))) == True{} : Bool}:
  match o:
    case None{}:
      h
    case Some{x}:
      h

def input_origin(+fp: E.Octets, +account: E.Octets, +key: W.Key, h: single_key(fp, account, False{}, key)) -> {E.owned(fp, account, False{}, E.single(P.in.bip32_derivations(W.derivation(key, True{})), P.in.tap_bip32_derivations(W.derivation(key, True{})))) == True{} : Bool}:
  match key:
    case W.OriginKey{False{}, pub, +raw, _, Nil{}, Nil{}}:
      plain(fp, account, False{}, pub, P.origin.read(raw), key_owned(fp, account, False{}, raw, h))
    case W.OriginKey{True{}, pub, +raw, _, Nil{}, Nil{}}:
      taproot(fp, account, False{}, List.drop(&2, Nat, pub, 1n), P.origin.read(raw), key_owned(fp, account, False{}, raw, h))
    case W.OriginKey{tap, pub, raw, script, Nil{}, Con{c, rest}}:
      match h:
    case W.OriginKey{tap, pub, raw, script, Con{w, ws}, cs}:
      match h:

def change_origin(+fp: E.Octets, +account: E.Octets, +key: W.Key, h: single_key(fp, account, True{}, key)) -> {E.change(fp, account, W.derivation(key, False{})) == True{} : Bool}:
  match key:
    case W.OriginKey{False{}, pub, +raw, _, Nil{}, Nil{}}:
      plain(fp, account, True{}, pub, P.origin.read(raw), key_owned(fp, account, True{}, raw, h))
    case W.OriginKey{True{}, pub, +raw, _, Nil{}, Nil{}}:
      taproot(fp, account, True{}, List.drop(&2, Nat, pub, 1n), P.origin.read(raw), key_owned(fp, account, True{}, raw, h))
    case W.OriginKey{tap, pub, raw, script, Nil{}, Con{c, rest}}:
      match h:
    case W.OriginKey{tap, pub, raw, script, Con{w, ws}, cs}:
      match h:

def change_key(fp: E.Octets, account: E.Octets, change: W.Change) -> Type:
  match change:
    case W.Exact{}:
      Unit
    case W.Reserved{_, key}:
      single_key(fp, account, True{}, key)

def or_right(a: Bool, +b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def outputs(+outs: List<&2, Tx.TxOut>, +change: W.Change, +fp: E.Octets, +account: E.Octets, h: change_key(fp, account, change)) -> {E.outputs_ok(W.metadata(outs, change), fp, account) == True{} : Bool}:
  match outs:
    case Nil{}:
      match change:
        case W.Exact{}:
          {==}
        case W.Reserved{_, +key}:
          +m = W.derivation(key, False{})
          +skip = Bool.not(E.claims(P.out.bip32_derivations(m), P.out.tap_bip32_derivations(m)))
          H.both(Bool.or(skip, E.change(fp, account, m)), True{}, or_right(skip, E.change(fp, account, m), change_origin(fp, account, key, h)), {==})
    case Con{_, tail}:
      outputs(tail, change, fp, account, h)

def spent(parent: Tx.Tx, vout: Nat, out: Tx.TxOut) -> Type:
  match parent:
    case Tx.Tx{_, _, outs, _}:
      {P.nth(Tx.TxOut, outs, vout) == Some{out} : Maybe<&2, Tx.TxOut>}

def parent_ok(+parent: Tx.Tx, +out: Tx.TxOut, +vout: Nat, +hash: E.Octets, +id: E.Octets, same: {id == hash : E.Octets}, hit: spent(parent, vout, out), full: {Tx.parse(Tx.serialize(parent)) == Some{parent} : Maybe<&2, Tx.Tx>}, witness: {P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))) == Some{out} : Maybe<&2, Tx.TxOut>}) -> {E.evidence(Tx.parse(Tx.serialize(parent)), P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), hash, vout, id) == True{} : Bool}:
  match parent:
    case Tx.Tx{+v, +ins, +outs, +lt}:
      +p = {Tx.Tx{v, ins, outs, lt} : Tx.Tx}
      %Equal.sym(Maybe<&2, Tx.Tx>, Tx.parse(Tx.serialize(p)), Some{p}, full) : {E.evidence(_, P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), hash, vout, id) == True{} : Bool}
      %Equal.sym(Maybe<&2, Tx.TxOut>, P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), Some{out}, witness) : {E.evidence(Some{p}, _, hash, vout, id) == True{} : Bool}
      %same : {E.evidence(Some{p}, Some{out}, _, vout, id) == True{} : Bool}
      H.accepts_spent(v, ins, outs, lt, out, vout, id, hit)

def funding(fp: E.Octets, account: E.Octets, xs: List<&2, W.Funding>, ids: List<&2, E.Octets>) -> Type:
  match xs ids:
    case Nil{} Nil{}:
      Unit
    case Con{W.Funding{Tx.OutPoint{hash, vout}, +parent, +out, key}, rest} Con{id, tail}:
      {id == hash : E.Octets} & spent(parent, vout, out) & {Tx.parse(Tx.serialize(parent)) == Some{parent} : Maybe<&2, Tx.Tx>} & {P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))) == Some{out} : Maybe<&2, Tx.TxOut>} & single_key(fp, account, False{}, key) & funding(fp, account, rest, tail)
    case _ _:
      Empty

def inputs(+xs: List<&2, W.Funding>, +ids: List<&2, E.Octets>, +fp: E.Octets, +account: E.Octets, h: funding(fp, account, xs, ids)) -> {E.inputs_ok(W.inputs(xs), W.maps(xs), ids, fp, account) == True{} : Bool}:
  match xs ids:
    case Nil{} Nil{}:
      {==}
    case Con{W.Funding{Tx.OutPoint{+hash, +vout}, +parent, +out, +key}, +rest} Con{+id, +tail}:
      (same, (hit, (full, (witness, (origin, more))))) = h
      +ev = E.evidence(Tx.parse(Tx.serialize(parent)), P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), hash, vout, id)
      +d = W.derivation(key, True{})
      +ow = E.owned(fp, account, False{}, E.single(P.in.bip32_derivations(d), P.in.tap_bip32_derivations(d)))
      first = H.both(ev, ow, parent_ok(parent, out, vout, hash, id, same, hit, full, witness), input_origin(fp, account, key, origin))
      H.both(Bool.and(ev, ow), E.inputs_ok(W.inputs(rest), W.maps(rest), tail, fp, account), first, inputs(rest, tail, fp, account, more))
    case Nil{} Con{id, tail}:
      match h:
    case Con{x, rest} Nil{}:
      match h:

def ready(tx: Maybe<&2, Tx.Tx>, p: P.Psbt, ids: List<&2, E.Octets>, fp: E.Octets, account: E.Octets) -> Bool:
  match tx p:
    case None{} _:
      False{}
    case Some{t} P.Psbt{_, ins, outs}:
      E.ready(t, ins, outs, ids, fp, account)

def package(+p: P.Psbt, ids: List<&2, E.Octets>, fp: E.Octets, account: E.Octets) -> Bool:
  ready(P.tx(p), p, ids, fp, account)

law built_ready:
  for +xs: List<&2, W.Funding>
  for +outs: List<&2, Tx.TxOut>
  for +change: W.Change
  for +ids: List<&2, E.Octets>
  for +fp: E.Octets
  for +account: E.Octets
  for coins: funding(fp, account, xs, ids)
  for reserved: change_key(fp, account, change)
  for unsigned: {P.unsigned(Tx.serialize.legacy(W.transaction(xs, outs, change))) == Some{W.transaction(xs, outs, change)} : Maybe<&2, Tx.Tx>}
  {package(W.build(xs, outs, change), ids, fp, account) == True{} : Bool}

def built_ready(xs, outs, change, ids, fp, account, coins, reserved, unsigned):
  +tx = W.transaction(xs, outs, change)
  %Equal.sym(Maybe<&2, Tx.Tx>, P.unsigned(Tx.serialize.legacy(tx)), Some{tx}, unsigned) : {ready(_, W.build(xs, outs, change), ids, fp, account) == True{} : Bool}
  H.both(E.inputs_ok(W.inputs(xs), W.maps(xs), ids, fp, account), E.outputs_ok(W.metadata(outs, change), fp, account), inputs(xs, ids, fp, account, coins), outputs(outs, change, fp, account, reserved))
