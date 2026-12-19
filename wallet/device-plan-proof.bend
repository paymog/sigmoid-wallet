import Base
import ./psbt.bend as W
import ./keypath.bend as K
import ./keypath-proof.bend as KP
import ../bitcoin/address.bend as Addr
import ../bitcoin/LAWS.bend as L
import ../bitcoin/PROOF.bend as R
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

def encoded(fp: E.Octets, account: E.Octets, change: Bool, raw: E.Octets) -> Type:
  &base:KP.BasePath -> &b:Nat -> &i:Nat ->
    {account == K.numbers(base) : E.Octets} & {raw == K.encode(fp, base, b, i) : E.Octets} &
    {Tx.len(fp) == 4n : Nat} & KP.fits(base) & L.W32(b) & L.W32(i) & branch_ok(change, b) & N.lt(i, 2147483648n)

def key_owned(+fp: E.Octets, +account: E.Octets, +change: Bool, +raw: E.Octets, h: encoded(fp, account, change, raw)) -> {E.owned(fp, account, change, P.origin.read(raw)) == True{} : Bool}:
  (+base, (+b, (+i, (path, (bytes, (width, (valid, (hb, (hi, (branch, index)))))))))) = h
  +o = {Some{P.Origin{fp, Tx.cat(K.numbers(base), [b, i])}} : Maybe<&2, P.Origin>}
  %Equal.sym(E.Octets, raw, K.encode(fp, base, b, i), bytes) : {E.owned(fp, account, change, P.origin.read(_)) == True{} : Bool}
  %Equal.sym(Maybe<&2, P.Origin>, P.origin.read(K.encode(fp, base, b, i)), o, KP.origin_roundtrip(fp, base, b, i, width, valid, hb, hi)) : {E.owned(fp, account, change, _) == True{} : Bool}
  %path : {E.owned(fp, account, change, Some{P.Origin{fp, Tx.cat(_, [b, i])}}) == True{} : Bool}
  H.both(P.same(fp, fp), E.under(account, Tx.cat(account, [b, i]), change), PF.refl(fp), prefix(account, [b, i], change, leaf_ok(change, b, i, branch, index)))

def single_key(fp: E.Octets, account: E.Octets, change: Bool, key: W.Key) -> Type:
  match key:
    case W.OriginKey{_, _, raw, _, Nil{}, Nil{}}:
      encoded(fp, account, change, raw)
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

def spent(parent: Tx.Tx, vout: Nat, out: Tx.TxOut) -> Data:
  match parent:
    case Tx.Tx{_, _, outs, _}:
      {P.nth(Tx.TxOut, outs, vout) == Some{out} : Maybe<&2, Tx.TxOut>}

def funding_id(+id: E.Octets, +hash: E.Octets, +ok: {Addr.same(id, hash) == True{} : Bool}) -> {id == hash : E.Octets}:
  match id hash:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      H.no({[] == y <> ys : E.Octets}, ok)
    case Con{x, xs} Nil{}:
      H.no({x <> xs == [] : E.Octets}, ok)
    case Con{+x, +xs} Con{+y, +ys}:
      head = N.eq_of_is_eq(x, y, B.eq_true_of_and_left(Nat.is_eq(x, y), Addr.same(xs, ys), ok))
      tail = funding_id(xs, ys, B.eq_true_of_and_right(Nat.is_eq(x, y), Addr.same(xs, ys), ok))
      %head : {x <> xs == _ <> ys : E.Octets}
      %tail : {x <> xs == x <> _ : E.Octets}
      {==}

def stored_id(~sha256: E.Octets -> E.Octets, parent: Maybe<&2, Tx.Tx>) -> Maybe<&2, E.Octets>:
  match parent:
    case None{}:
      None{}
    case Some{tx}:
      Some{sha256(sha256(Tx.serialize.legacy(tx)))}

def first_parent(maps: List<&2, List<&2, P.Entry>>) -> Maybe<&2, Tx.Tx>:
  match maps:
    case Nil{}:
      None{}
    case Con{m, _}:
      P.in.non_witness_utxo(m)

# Build.funding stores the computed ID and checks the supplied ID in reverse byte order.
law prepared_parent:
  for ~sha256: E.Octets -> E.Octets
  for +parent: Tx.Tx
  for +txid: E.Octets
  for +vout: Nat
  for +out: Tx.TxOut
  for +key: W.Key
  for valid: L.Valid(parent)
  for checked: {Addr.same(sha256(sha256(Tx.serialize.legacy(parent))), List.reverse(&2, Nat, txid)) == True{} : Bool}
  {stored_id(sha256, first_parent(W.maps([W.Funding{Tx.OutPoint{sha256(sha256(Tx.serialize.legacy(parent))), vout}, parent, out, key}]))) == Some{List.reverse(&2, Nat, txid)} : Maybe<&2, E.Octets>} &
  {W.inputs([W.Funding{Tx.OutPoint{sha256(sha256(Tx.serialize.legacy(parent))), vout}, parent, out, key}]) == [Tx.TxIn{Tx.OutPoint{List.reverse(&2, Nat, txid), vout}, [], 4294967293n, []}] : List<&2, Tx.TxIn>}

def prepared_parent(sha256, parent, txid, vout, out, key, valid, checked):
  +hash = sha256(sha256(Tx.serialize.legacy(parent)))
  +id = List.reverse(&2, Nat, txid)
  +eq = funding_id(hash, id, checked)
  (%Equal.sym(Maybe<&2, Tx.Tx>, Tx.parse(Tx.serialize(parent)), Some{parent}, L.roundtrip(parent, valid)) : {stored_id(sha256, _) == Some{id} : Maybe<&2, E.Octets>}
   %eq : {Some{hash} == Some{_} : Maybe<&2, E.Octets>}
   {==},
   %eq : {[Tx.TxIn{Tx.OutPoint{hash, vout}, [], 4294967293n, []}] == [Tx.TxIn{Tx.OutPoint{_, vout}, [], 4294967293n, []}] : List<&2, Tx.TxIn>}
   {==})

def valid_output(+outs: List<&2, Tx.TxOut>, +vout: Nat, +out: Tx.TxOut, +valid: L.Outs(outs), +hit: {P.nth(Tx.TxOut, outs, vout) == Some{out} : Maybe<&2, Tx.TxOut>}) -> L.Out(out):
  match outs:
    case Nil{}:
      Empty.absurd(L.Out(out), R.none_some(Tx.TxOut, out, hit))
    case Con{+x, +xs}:
      match vout:
        case 0n:
          (+head, _) = valid
          %R.some_inj(Tx.TxOut, x, x, out, hit) : L.Out(_)
          head
        case 1n+j:
          (_, +tail) = valid
          valid_output(xs, j, out, tail, hit)

def parent_ok(+parent: Tx.Tx, +out: Tx.TxOut, +vout: Nat, +hash: E.Octets, +id: E.Octets, checked: {Addr.same(id, hash) == True{} : Bool}, +hit: spent(parent, vout, out), +valid: L.Valid(parent)) -> {E.evidence(Tx.parse(Tx.serialize(parent)), P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), hash, vout, id) == True{} : Bool}:
  match parent:
    case Tx.Tx{v, Nil{}, outs, lt}:
      match valid:
    case Tx.Tx{+v, Con{+x, +xs}, +outs, +lt}:
      (+hv, (+hl, (+hi, (+hc, (+ho, +hd))))) = valid
      +ins : List<&2, Tx.TxIn> = x <> xs
      +p = {Tx.Tx{v, ins, outs, lt} : Tx.Tx}
      same = funding_id(id, hash, checked)
      full = L.roundtrip(p, (hv, (hl, (hi, (hc, (ho, hd))))))
      witness = R.fx.utxo(out, valid_output(outs, vout, out, ho, hit))
      %Equal.sym(Maybe<&2, Tx.Tx>, Tx.parse(Tx.serialize(p)), Some{p}, full) : {E.evidence(_, P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), hash, vout, id) == True{} : Bool}
      %Equal.sym(Maybe<&2, Tx.TxOut>, P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), Some{out}, witness) : {E.evidence(Some{p}, _, hash, vout, id) == True{} : Bool}
      %same : {E.evidence(Some{p}, Some{out}, _, vout, id) == True{} : Bool}
      H.accepts_spent(v, ins, outs, lt, out, vout, id, hit)

def funding(fp: E.Octets, account: E.Octets, xs: List<&2, W.Funding>, ids: List<&2, E.Octets>) -> Type:
  match xs ids:
    case Nil{} Nil{}:
      Unit
    case Con{W.Funding{Tx.OutPoint{hash, vout}, +parent, +out, key}, rest} Con{id, tail}:
      {Addr.same(id, hash) == True{} : Bool} & spent(parent, vout, out) & L.Valid(parent) & single_key(fp, account, False{}, key) & funding(fp, account, rest, tail)
    case _ _:
      Empty

def inputs(+xs: List<&2, W.Funding>, +ids: List<&2, E.Octets>, +fp: E.Octets, +account: E.Octets, h: funding(fp, account, xs, ids)) -> {E.inputs_ok(W.inputs(xs), W.maps(xs), ids, fp, account) == True{} : Bool}:
  match xs ids:
    case Nil{} Nil{}:
      {==}
    case Con{W.Funding{Tx.OutPoint{+hash, +vout}, +parent, +out, +key}, +rest} Con{+id, +tail}:
      (checked, (hit, (valid, (origin, more)))) = h
      +ev = E.evidence(Tx.parse(Tx.serialize(parent)), P.whole(Tx.TxOut, Tx.rtxout(Tx.txout(out))), hash, vout, id)
      +d = W.derivation(key, True{})
      +ow = E.owned(fp, account, False{}, E.single(P.in.bip32_derivations(d), P.in.tap_bip32_derivations(d)))
      first = H.both(ev, ow, parent_ok(parent, out, vout, hash, id, checked, hit, valid), input_origin(fp, account, key, origin))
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

def bare(+xs: List<&2, W.Funding>) -> {R.strip(W.inputs(xs)) == W.inputs(xs) : List<&2, Tx.TxIn>}:
  match xs:
    case Nil{}:
      {==}
    case Con{W.Funding{+point, _, _, _}, +rest}:
      +input = {Tx.TxIn{point, [], 4294967293n, []} : Tx.TxIn}
      %bare(rest) : {input <> R.strip(W.inputs(rest)) == input <> _ : List<&2, Tx.TxIn>}
      {==}

def unsigned_ok(+xs: List<&2, W.Funding>, +ys: List<&2, Tx.TxOut>, +hi: L.Ins(W.inputs(xs)), +hc: L.W32(Tx.count(Tx.TxIn, W.inputs(xs))), +ho: L.Outs(ys), +hd: L.W32(Tx.count(Tx.TxOut, ys))) ->
  {P.unsigned(Tx.serialize.legacy(Tx.Tx{2n, W.inputs(xs), ys, 0n})) == Some{Tx.Tx{2n, W.inputs(xs), ys, 0n}} : Maybe<&2, Tx.Tx>}:
  +ins = W.inputs(xs)
  +tx = {Tx.Tx{2n, ins, ys, 0n} : Tx.Tx}
  +end = Tx.le(4n, 0n)
  +rest = Tx.cat(Tx.body(ins, ys), end)
  %Equal.sym(Maybe<&2, Tx.Got<Nat>>, Tx.rle(4n, Tx.cat(Tx.le(4n, 2n), rest)), R.G(Nat, 2n, rest), R.rt_le(4n, 2n, rest, R.fits_lt(4n, 2n, {==}))) : {P.unsigned.tx(_) == Some{tx} : Maybe<&2, Tx.Tx>}
  %Equal.sym(Maybe<&2, Tx.Got<Tx.Body>>, Tx.rbody(rest), R.G(Tx.Body, Tx.Body{R.strip(ins), ys}, end), R.rt_body(ins, ys, end, hi, hc, ho, hd)) : {P.unsigned.body(2n, _) == Some{tx} : Maybe<&2, Tx.Tx>}
  %Equal.sym(Maybe<&2, Tx.Got<Nat>>, Tx.rle(4n, end), R.G(Nat, 0n, []), R.rt_le_end(0n, {==})) : {Tx.final(2n, R.strip(ins), ys, _) == Some{tx} : Maybe<&2, Tx.Tx>}
  %bare(xs) : {Some{Tx.Tx{2n, R.strip(ins), ys, 0n}} == Some{Tx.Tx{2n, _, ys, 0n}} : Maybe<&2, Tx.Tx>}
  {==}

law built_ready:
  for +xs: List<&2, W.Funding>
  for +outs: List<&2, Tx.TxOut>
  for +change: W.Change
  for +ids: List<&2, E.Octets>
  for +fp: E.Octets
  for +account: E.Octets
  for coins: funding(fp, account, xs, ids)
  for reserved: change_key(fp, account, change)
  for hi: L.Ins(W.inputs(xs))
  for hc: L.W32(Tx.count(Tx.TxIn, W.inputs(xs)))
  for ho: L.Outs(W.append_change(change, outs))
  for hd: L.W32(Tx.count(Tx.TxOut, W.append_change(change, outs)))
  {package(W.build(xs, outs, change), ids, fp, account) == True{} : Bool}

def built_ready(xs, outs, change, ids, fp, account, coins, reserved, hi, hc, ho, hd):
  unsigned = unsigned_ok(xs, W.append_change(change, outs), hi, hc, ho, hd)
  +tx = W.transaction(xs, outs, change)
  %Equal.sym(Maybe<&2, Tx.Tx>, P.unsigned(Tx.serialize.legacy(tx)), Some{tx}, unsigned) : {ready(_, W.build(xs, outs, change), ids, fp, account) == True{} : Bool}
  H.both(E.inputs_ok(W.inputs(xs), W.maps(xs), ids, fp, account), E.outputs_ok(W.metadata(outs, change), fp, account), inputs(xs, ids, fp, account, coins), outputs(outs, change, fp, account, reserved))
