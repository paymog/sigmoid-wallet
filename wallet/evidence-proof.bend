import Base
import ./evidence.bend as E
import ./keypath.bend as K
import ./keypath-proof.bend as KP
import ./coverage-proof.bend as C
import ./multi.bend as M
import ./multi-proof.bend as MP
import ./psbt.bend as W
import ../bitcoin/LAWS.bend as L
import ../bitcoin/PROOF.bend as R
import ../bitcoin/address.bend as Addr
import ./preflight-proof.bend as PF
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def no(-T: Type, h: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, B.false_ne_true()(h))

def both(a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      no({Bool.and(False{}, b) == True{} : Bool}, ha)

def out_eq(+a: Tx.TxOut, +b: Tx.TxOut, +h: {E.same_out(a, b) == True{} : Bool}) -> {a == b : Tx.TxOut}:
  match a b:
    case Tx.TxOut{Tx.Sats{+h1, +l1}, +s1} Tx.TxOut{Tx.Sats{+h2, +l2}, +s2}:
      +rest = Bool.and(Nat.is_eq(l1, l2), P.same(s1, s2))
      +r = B.eq_true_of_and_right(Nat.is_eq(h1, h2), rest, h)
      eh = N.eq_of_is_eq(h1, h2, B.eq_true_of_and_left(Nat.is_eq(h1, h2), rest, h))
      el = N.eq_of_is_eq(l1, l2, B.eq_true_of_and_left(Nat.is_eq(l1, l2), P.same(s1, s2), r))
      es = PF.equal(s1, s2, B.eq_true_of_and_right(Nat.is_eq(l1, l2), P.same(s1, s2), r))
      %eh : {Tx.TxOut{Tx.Sats{h1, l1}, s1} == Tx.TxOut{Tx.Sats{_, l2}, s2} : Tx.TxOut}
      %el : {Tx.TxOut{Tx.Sats{h1, l1}, s1} == Tx.TxOut{Tx.Sats{h1, _}, s2} : Tx.TxOut}
      %es : {Tx.TxOut{Tx.Sats{h1, l1}, s1} == Tx.TxOut{Tx.Sats{h1, l1}, _} : Tx.TxOut}
      {==}

def out_refl(+o: Tx.TxOut) -> {E.same_out(o, o) == True{} : Bool}:
  match o:
    case Tx.TxOut{Tx.Sats{+h, +l}, +s}:
      both(Nat.is_eq(h, h), Bool.and(Nat.is_eq(l, l), P.same(s, s)), N.is_eq_refl(h), both(Nat.is_eq(l, l), P.same(s, s), N.is_eq_refl(l), PF.refl(s)))

def spends_eq(+m: Maybe<&2, Tx.TxOut>, +o: Tx.TxOut, +h: {E.spends(m, o) == True{} : Bool}) -> {m == Some{o} : Maybe<&2, Tx.TxOut>}:
  match m:
    case None{}:
      no({None{} == Some{o} : Maybe<&2, Tx.TxOut>}, h)
    case Some{+x}:
      %out_eq(x, o, h) : {Some{x} == Some{_} : Maybe<&2, Tx.TxOut>}
      {==}

# The parent has the ID that the input spends, and its spent output is the witness UTXO.
def linked(parent: Maybe<&2, Tx.Tx>, out: Maybe<&2, Tx.TxOut>, hash: E.Octets, vout: Nat, id: E.Octets) -> Type:
  match parent out:
    case Some{Tx.Tx{_, _, outs, _}} Some{o}:
      {id == hash : List<&2, Nat>} & {P.nth(Tx.TxOut, outs, vout) == Some{o} : Maybe<&2, Tx.TxOut>}
    case _ _:
      Empty

def held(fp: E.Octets, o: Maybe<&2, P.Origin>) -> Type:
  match o:
    case None{}:
      Empty
    case Some{P.Origin{f, path}}:
      {fp == f : List<&2, Nat>}

def spends_parent(+parent: Maybe<&2, Tx.Tx>, +out: Maybe<&2, Tx.TxOut>, +hash: E.Octets, +vout: Nat, +id: E.Octets, +ok: {E.evidence(parent, out, hash, vout, id) == True{} : Bool}) -> linked(parent, out, hash, vout, id):
  match parent out:
    case Some{Tx.Tx{v, ins, +outs, lt}} Some{+o}:
      +hit = E.spends(P.nth(Tx.TxOut, outs, vout), o)
      (PF.equal(id, hash, B.eq_true_of_and_left(P.same(id, hash), hit, ok)), spends_eq(P.nth(Tx.TxOut, outs, vout), o, B.eq_true_of_and_right(P.same(id, hash), hit, ok)))
    case Some{Tx.Tx{v, ins, outs, lt}} None{}:
      no(Empty, ok)
    case None{} Some{o}:
      no(Empty, ok)
    case None{} None{}:
      no(Empty, ok)

def owned_fingerprint(+fp: E.Octets, +account: List<&2, Nat>, +change: Bool, +o: Maybe<&2, P.Origin>, ok: {E.owned(fp, account, change, o) == True{} : Bool}) -> held(fp, o):
  match o:
    case None{}:
      no(Empty, ok)
    case Some{P.Origin{+f, +path}}:
      PF.equal(fp, f, B.eq_true_of_and_left(P.same(fp, f), E.under(account, path, change), ok))

def funded(fp: E.Octets, ins: List<&2, Tx.TxIn>, maps: List<&2, List<&2, P.Entry>>, ids: List<&2, E.Octets>) -> Type:
  match ins maps ids:
    case Nil{} Nil{} Nil{}:
      Unit
    case Con{Tx.TxIn{Tx.OutPoint{hash, vout}, _, _, _}, xs} Con{m, ms} Con{id, rest}:
      linked(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id) & held(fp, E.single(P.in.bip32_derivations(m), P.in.tap_bip32_derivations(m))) & funded(fp, xs, ms, rest)
    case _ _ _:
      Empty

# Every input of an accepted package carries its full parent and a key origin with the account fingerprint.
law exported_inputs:
  for +fp: E.Octets
  for +account: List<&2, Nat>
  for +ins: List<&2, Tx.TxIn>
  for +maps: List<&2, List<&2, P.Entry>>
  for +ids: List<&2, E.Octets>
  for +ok: {E.inputs_ok(ins, maps, ids, fp, account) == True{} : Bool}
  funded(fp, ins, maps, ids)

def exported_inputs(fp, account, ins, maps, ids, ok):
  match ins maps ids:
    case Nil{} Nil{} Nil{}:
      Unit{}
    case Con{Tx.TxIn{Tx.OutPoint{+hash, +vout}, s, q, w}, +xs} Con{+m, +ms} Con{+id, +rest}:
      +ev = E.evidence(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id)
      +ow = E.owned(fp, account, False{}, E.single(P.in.bip32_derivations(m), P.in.tap_bip32_derivations(m)))
      +tl = E.inputs_ok(xs, ms, rest, fp, account)
      +first = B.eq_true_of_and_left(Bool.and(ev, ow), tl, ok)
      (spends_parent(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id, B.eq_true_of_and_left(ev, ow, first)), (owned_fingerprint(fp, account, False{}, E.single(P.in.bip32_derivations(m), P.in.tap_bip32_derivations(m)), B.eq_true_of_and_right(ev, ow, first)), exported_inputs(fp, account, xs, ms, rest, B.eq_true_of_and_right(Bool.and(ev, ow), tl, ok))))
    case Nil{} Nil{} Con{id, rest}:
      no(Empty, ok)
    case Nil{} Con{m, ms} Nil{}:
      no(Empty, ok)
    case Nil{} Con{m, ms} Con{id, rest}:
      no(Empty, ok)
    case Con{x, xs} Nil{} Nil{}:
      no(Empty, ok)
    case Con{x, xs} Nil{} Con{id, rest}:
      no(Empty, ok)
    case Con{x, xs} Con{m, ms} Nil{}:
      no(Empty, ok)

# Evidence does not refuse everything: a parent with the claimed ID and the spent output passes.
law accepts_spent:
  for v: Nat
  for ins: List<&2, Tx.TxIn>
  for +outs: List<&2, Tx.TxOut>
  for lt: Nat
  for +o: Tx.TxOut
  for +vout: Nat
  for +id: E.Octets
  for h: {P.nth(Tx.TxOut, outs, vout) == Some{o} : Maybe<&2, Tx.TxOut>}
  {E.evidence(Some{Tx.Tx{v, ins, outs, lt}}, Some{o}, id, vout, id) == True{} : Bool}

def accepts_spent(v, ins, outs, lt, o, vout, id, h):
  %Equal.sym(Maybe<&2, Tx.TxOut>, P.nth(Tx.TxOut, outs, vout), Some{o}, h) : {Bool.and(P.same(id, id), E.spends(_, o)) == True{} : Bool}
  both(P.same(id, id), E.same_out(o, o), PF.refl(id), out_refl(o))

def last(path: E.Octets, result: Maybe<&2, E.Spot>) -> Type:
  &prefix:E.Octets -> &b:Nat -> &i:Nat -> {path == Tx.cat(prefix, [b, i]) : E.Octets} & {result == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}

def prepend(+x: Nat, path: E.Octets, result: Maybe<&2, E.Spot>, h: last(path, result)) -> last(x <> path, result):
  (+prefix, (+b, (+i, (eq, spot)))) = h
  (x <> prefix, (b, (i, (Equal.cong(E.Octets, E.Octets, t => x <> t, path, Tx.cat(prefix, [b, i]), eq), spot))))

def last_pair(+rest: E.Octets, +x: Nat, +y: Nat) -> last(x <> y <> rest, E.spot(x <> y <> rest)):
  match rest:
    case Nil{}:
      ([], (x, (y, ({==}, {==}))))
    case Con{+z, +tail}:
      prepend(x, y <> z <> tail, E.spot(y <> z <> tail), last_pair(tail, y, z))

def reading(ds: C.Origins, result: Maybe<&2, E.Spot>) -> Type:
  match ds:
    case Nil{}:
      {result == None{} : Maybe<&2, E.Spot>}
    case Con{P.Derivation{_, P.Origin{_, Nil{}}}, _}:
      {result == None{} : Maybe<&2, E.Spot>}
    case Con{P.Derivation{_, P.Origin{_, [_]}}, _}:
      {result == None{} : Maybe<&2, E.Spot>}
    case Con{P.Derivation{_, P.Origin{_, x <> y <> rest}}, _}:
      last(x <> y <> rest, result)

law first_origin:
  for +ds: C.Origins
  reading(ds, E.first(ds))

def first_origin(ds):
  match ds:
    case Nil{}:
      {==}
    case Con{P.Derivation{_, P.Origin{_, Nil{}}}, _}:
      {==}
    case Con{P.Derivation{_, P.Origin{_, [_]}}, _}:
      {==}
    case Con{P.Derivation{_, P.Origin{_, Con{+x, Con{+y, +rest}}}}, _}:
      last_pair(rest, x, y)

def skip_step(x: Nat, base: E.Octets, b: Nat, i: Nat) -> {E.spot(x <> Tx.cat(base, [b, i])) == E.spot(Tx.cat(base, [b, i])) : Maybe<&2, E.Spot>}:
  match base:
    case Nil{}:
      {==}
    case [x]:
      {==}
    case Con{_, Con{_, _}}:
      {==}

def suffix(+base: E.Octets, +b: Nat, +i: Nat) -> {E.spot(Tx.cat(base, [b, i])) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}:
  match base:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Maybe<&2, E.Spot>, E.spot(x <> Tx.cat(rest, [b, i])), E.spot(Tx.cat(rest, [b, i])), Some{E.Spot{b, i}}, skip_step(x, rest, b, i), suffix(rest, b, i))

# Every expected entry is in the map with its value.
def present(m: List<&2, P.Entry>, expected: List<&2, P.Entry>) -> Type:
  match expected:
    case Nil{}:
      Unit
    case Con{P.Entry{key, value}, rest}:
      {P.get(m, key) == Some{value} : Maybe<&2, List<&2, Nat>>} & present(m, rest)

def paid(out: Maybe<&2, Tx.TxOut>, script: E.Octets) -> Type:
  match out:
    case None{}:
      Empty
    case Some{Tx.TxOut{_, raw}}:
      {raw == script : List<&2, Nat>}

def cosigned(input: Tx.TxIn, m: List<&2, P.Entry>, id: E.Octets, expected: List<&2, P.Entry>, keys: Nat, script: E.Octets) -> Type:
  match input:
    case Tx.TxIn{Tx.OutPoint{hash, vout}, _, _, _}:
      linked(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id) & present(m, expected) & {List.length(&2, P.Derivation, P.in.bip32_derivations(m)) == keys : Nat} & paid(P.in.witness_utxo(m), script)

def holds_eq(+found: Maybe<&2, List<&2, Nat>>, +value: E.Octets, +h: {E.holds(found, value) == True{} : Bool}) -> {found == Some{value} : Maybe<&2, List<&2, Nat>>}:
  match found:
    case None{}:
      no({None{} == Some{value} : Maybe<&2, List<&2, Nat>>}, h)
    case Some{+x}:
      %PF.equal(x, value, h) : {Some{x} == Some{_} : Maybe<&2, List<&2, Nat>>}
      {==}

def carries_present(+m: List<&2, P.Entry>, +expected: List<&2, P.Entry>, +h: {E.carries(m, expected) == True{} : Bool}) -> present(m, expected):
  match expected:
    case Nil{}:
      Unit{}
    case Con{P.Entry{+key, +value}, +rest}:
      (holds_eq(P.get(m, key), value, B.eq_true_of_and_left(E.holds(P.get(m, key), value), E.carries(m, rest), h)), carries_present(m, rest, B.eq_true_of_and_right(E.holds(P.get(m, key), value), E.carries(m, rest), h)))

def pays_paid(+out: Maybe<&2, Tx.TxOut>, +script: E.Octets, +h: {E.pays(out, script) == True{} : Bool}) -> paid(out, script):
  match out:
    case None{}:
      no(Empty, h)
    case Some{Tx.TxOut{v, +raw}}:
      PF.equal(raw, script, h)

# MK.children appends the same suffix to each account's encoded prefix.
def child(raw: E.Octets, b: Nat, i: Nat) -> Data:
  +Sigma<E.Octets, fp => +Sigma<KP.BasePath, base =>
    L.Both({Tx.len(fp) == 4n : Nat}, L.Both(KP.fits(base),
      {raw == Tx.cat(Tx.cat(fp, K.steps(base)), KP.suffix(b, i)) : E.Octets}))>>

def children(es: C.Entries, +b: Nat, +i: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{P.Entry{_, raw}, rest}:
      L.Both(child(raw, b, i), children(rest, b, i))

def decoded(+raw: E.Octets, +b: Nat, +i: Nat, +hb: L.W32(b), +hi: L.W32(i), h: child(raw, b, i)) ->
  &o:P.Origin -> {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>} & {E.first([P.Derivation{[], o}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}:
  (+fp, (+base, (width, (valid, bytes)))) = h
  %Equal.sym(E.Octets, raw, Tx.cat(Tx.cat(fp, K.steps(base)), KP.suffix(b, i)), bytes) :
    &o:P.Origin -> {P.origin.read(_) == Some{o} : Maybe<&2, P.Origin>} & {E.first([P.Derivation{[], o}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}
  %R.ssoc(fp, K.steps(base), KP.suffix(b, i)) :
    &o:P.Origin -> {P.origin.read(_) == Some{o} : Maybe<&2, P.Origin>} & {E.first([P.Derivation{[], o}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}
  (P.Origin{fp, Tx.cat(K.numbers(base), [b, i])}, (KP.origin_roundtrip(fp, base, b, i, width, valid, hb, hi), suffix(K.numbers(base), b, i)))

def cover_head(+m: C.Entries, +ty: Nat, +pub: E.Octets, +raw: E.Octets, rest: C.Entries, b: Nat, i: Nat,
  value: {P.get(m, ty <> pub) == Some{raw} : Maybe<&2, E.Octets>},
  h: &o:P.Origin -> {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>} & {E.first([P.Derivation{[], o}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>},
  more: C.covered(P.derivations.of(P.of.type(ty, m)), rest)) -> C.covered(P.derivations.of(P.of.type(ty, m)), P.Entry{pub, raw} <> rest):
  (+o, (+read, _)) = h
  (o, (read, (C.lookup(m, ty, pub, raw, o, value, read), more)))

def cover(+es: C.Entries, +m: C.Entries, +ty: Nat, +extra: C.Entries, +b: Nat, +i: Nat, +hb: L.W32(b), +hi: L.W32(i), paths: children(es, b, i),
  all: present(m, List.append(&2, P.Entry, W.others(es, ty), extra))) -> C.covered(P.derivations.of(P.of.type(ty, m)), es):
  match es:
    case Nil{}:
      Unit{}
    case Con{P.Entry{+pub, +raw}, +rest}:
      (head, tail) = paths
      (value, more) = all
      cover_head(m, ty, pub, raw, rest, b, i, value, decoded(raw, b, i, hb, hi, head), cover(rest, m, ty, extra, b, i, hb, hi, tail, more))

def same_leaf(+o: P.Origin, +pub: E.Octets, +b: Nat, +i: Nat, hit: {E.first([P.Derivation{[], o}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}) ->
  {E.first([P.Derivation{pub, o}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}:
  match o:
    case P.Origin{_, _}:
      hit

def at_leaf(+raw: E.Octets, +pub: E.Octets, +o: P.Origin, +b: Nat, +i: Nat, read: {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>},
  h: &p:P.Origin -> {P.origin.read(raw) == Some{p} : Maybe<&2, P.Origin>} & {E.first([P.Derivation{[], p}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}) ->
  {E.first([P.Derivation{pub, o}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}:
  (+p, (expected, spot)) = h
  same = Equal.trans(Maybe<&2, P.Origin>, Some{o}, P.origin.read(raw), Some{p}, Equal.sym(Maybe<&2, P.Origin>, P.origin.read(raw), Some{o}, read), expected)
  %Equal.sym(P.Origin, o, p, R.some_inj(P.Origin, o, o, p, same)) : {E.first([P.Derivation{pub, _}]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}
  same_leaf(p, pub, b, i, spot)

def shared(+es: C.Entries, +b: Nat, +i: Nat, +hb: L.W32(b), +hi: L.W32(i), paths: children(es, b, i), +d: P.Derivation, listed: C.listed(d, es)) ->
  {E.first([d]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}:
  match es:
    case Nil{}:
      match listed:
    case Con{P.Entry{+pub, +raw}, +rest}:
      (head, tail) = paths
      match listed:
        case Inl{Tuple{+o, Tuple{read, eq}}}:
          %Equal.sym(P.Derivation, d, P.Derivation{pub, o}, eq) : {E.first([_]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}
          at_leaf(raw, pub, o, b, i, read, decoded(raw, b, i, hb, hi, head))
        case Inr{more}:
          shared(rest, b, i, hb, hi, tail, d, more)

def only_children(ds: C.Origins, es: C.Entries, b: Nat, i: Nat) -> Type:
  @+d:P.Derivation -> C.member(d, ds) -> C.listed(d, es) & {E.first([d]) == Some{E.Spot{b, i}} : Maybe<&2, E.Spot>}

def origins(+es: C.Entries, +m: C.Entries, +ty: Nat, +extra: C.Entries, +b: Nat, +i: Nat, +hb: L.W32(b), +hi: L.W32(i), +paths: children(es, b, i),
  checked: {M.distinct(K.keys(es)) == True{} : Bool}, all: present(m, List.append(&2, P.Entry, W.others(es, ty), extra)),
  size: {C.count(P.derivations.of(P.of.type(ty, m))) == List.length(&2, P.Entry, es) : Nat}) -> only_children(P.derivations.of(P.of.type(ty, m)), es, b, i):
  +d => hit =>
    +listed = C.exhaustive(es, P.derivations.of(P.of.type(ty, m)), MP.distinct_nodup(K.keys(es), checked), cover(es, m, ty, extra, b, i, hb, hi, paths, all), size, d, hit)
    (listed, shared(es, b, i, hb, hi, paths, d, listed))

def witness_present(es: C.Entries, m: C.Entries, witness: E.Octets, all: present(m, List.append(&2, P.Entry, W.others(es, 2n), [P.Entry{[1n], witness}]))) ->
  {P.get(m, [1n]) == Some{witness} : Maybe<&2, E.Octets>}:
  match es:
    case Nil{}:
      (value, _) = all
      value
    case Con{P.Entry{_, _}, rest}:
      (_, more) = all
      witness_present(rest, m, witness, more)

def no_tap(ds: List<&2, P.TapDerivation>, ok: {Bool.not(E.claims([], ds)) == True{} : Bool}) -> {ds == [] : List<&2, P.TapDerivation>}:
  match ds:
    case Nil{}:
      {==}
    case Con{x, xs}:
      no({x <> xs == [] : List<&2, P.TapDerivation>}, ok)

law cosigned_change:
  for ~sha256: E.Octets -> E.Octets
  for +k: Nat
  for +i: Nat
  for +pub: E.Octets
  for +raw: E.Octets
  for +rest: C.Entries
  for +m: C.Entries
  for +out: Tx.TxOut
  for hi: L.W32(i)
  for paths: children(P.Entry{pub, raw} <> rest, 1n, i)
  for +ok: {Bool.and(M.distinct(K.keys(P.Entry{pub, raw} <> rest)),
    E.cosigned_output(m, W.derivation(W.OriginKey{False{}, pub, raw, Addr.segwit.script(0n, sha256(M.script(k, K.keys(P.Entry{pub, raw} <> rest)))), M.script(k, K.keys(P.Entry{pub, raw} <> rest)), rest}, False{}),
      List.length(&2, P.Entry, P.Entry{pub, raw} <> rest), out, Addr.segwit.script(0n, sha256(M.script(k, K.keys(P.Entry{pub, raw} <> rest)))))) == True{} : Bool}
  paid(Some{out}, Addr.segwit.script(0n, sha256(M.script(k, K.keys(P.Entry{pub, raw} <> rest))))) &
    {P.get(m, [1n]) == Some{M.script(k, K.keys(P.Entry{pub, raw} <> rest))} : Maybe<&2, E.Octets>} &
    {P.out.tap_bip32_derivations(m) == [] : List<&2, P.TapDerivation>} &
    only_children(P.out.bip32_derivations(m), P.Entry{pub, raw} <> rest, 1n, i)

def cosigned_change(sha256, k, i, pub, raw, rest, m, out, hi, paths, ok):
  +es : C.Entries = P.Entry{pub, raw} <> rest
  +unique = M.distinct(K.keys(es))
  +witness = M.script(k, K.keys(es))
  +script = Addr.segwit.script(0n, sha256(witness))
  +expected = W.derivation(W.OriginKey{False{}, pub, raw, script, witness, rest}, False{})
  +n = List.length(&2, P.Entry, es)
  +check = E.cosigned_output(m, expected, n, out, script)
  +ca = E.carries(m, expected)
  +le = Nat.is_eq(C.count(P.out.bip32_derivations(m)), n)
  +nt = Bool.not(E.claims([], P.out.tap_bip32_derivations(m)))
  +pa = E.pays(Some{out}, script)
  +r1 = B.eq_true_of_and_right(unique, check, ok)
  +r2 = B.eq_true_of_and_right(ca, Bool.and(le, Bool.and(nt, pa)), r1)
  +r3 = B.eq_true_of_and_right(le, Bool.and(nt, pa), r2)
  +all = B.eq_true_of_and_left(ca, Bool.and(le, Bool.and(nt, pa)), r1)
  size = N.eq_of_is_eq(C.count(P.out.bip32_derivations(m)), n, B.eq_true_of_and_left(le, Bool.and(nt, pa), r2))
  listed = origins(es, m, 2n, [P.Entry{[1n], witness}], 1n, i, {==}, hi, paths, B.eq_true_of_and_left(unique, check, ok), carries_present(m, expected, all), size)
  (pays_paid(Some{out}, script, B.eq_true_of_and_right(nt, pa, r3)), (witness_present(es, m, witness, carries_present(m, expected, all)), (no_tap(P.out.tap_bip32_derivations(m), B.eq_true_of_and_left(nt, pa, r3)), listed)))

# The generic input check binds the supplied entries, count, spent script and parent.
law cosigned_package:
  for +input: Tx.TxIn
  for +m: List<&2, P.Entry>
  for +id: E.Octets
  for +expected: List<&2, P.Entry>
  for +keys: Nat
  for +script: E.Octets
  for +ok: {E.cosigned_input(input, m, id, expected, keys, script) == True{} : Bool}
  cosigned(input, m, id, expected, keys, script)

def cosigned_package(input, m, id, expected, keys, script, ok):
  match input:
    case Tx.TxIn{Tx.OutPoint{+hash, +vout}, s, q, w}:
      +ev = E.evidence(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id)
      +ca = E.carries(m, expected)
      +le = Nat.is_eq(List.length(&2, P.Derivation, P.in.bip32_derivations(m)), keys)
      +nt = Bool.not(E.claims([], P.in.tap_bip32_derivations(m)))
      +pa = E.pays(P.in.witness_utxo(m), script)
      +r1 = B.eq_true_of_and_right(ev, Bool.and(ca, Bool.and(le, Bool.and(nt, pa))), ok)
      +r2 = B.eq_true_of_and_right(ca, Bool.and(le, Bool.and(nt, pa)), r1)
      +r3 = B.eq_true_of_and_right(le, Bool.and(nt, pa), r2)
      (spends_parent(P.in.non_witness_utxo(m), P.in.witness_utxo(m), hash, vout, id, B.eq_true_of_and_left(ev, Bool.and(ca, Bool.and(le, Bool.and(nt, pa))), ok)), (carries_present(m, expected, B.eq_true_of_and_left(ca, Bool.and(le, Bool.and(nt, pa)), r1)), (N.eq_of_is_eq(List.length(&2, P.Derivation, P.in.bip32_derivations(m)), keys, B.eq_true_of_and_left(le, Bool.and(nt, pa), r2)), pays_paid(P.in.witness_utxo(m), script, B.eq_true_of_and_right(nt, pa, r3)))))

def input_origins(+input: Tx.TxIn, +es: C.Entries, +m: C.Entries, +extra: C.Entries, id: E.Octets, script: E.Octets, +b: Nat, +i: Nat, hb: L.W32(b), hi: L.W32(i), paths: children(es, b, i),
  checked: {M.distinct(K.keys(es)) == True{} : Bool}, h: cosigned(input, m, id, List.append(&2, P.Entry, W.others(es, 6n), extra), List.length(&2, P.Entry, es), script)) ->
  only_children(P.in.bip32_derivations(m), es, b, i):
  match input:
    case Tx.TxIn{Tx.OutPoint{_, _}, _, _, _}:
      (_, (all, (size, _))) = h
      origins(es, m, 6n, extra, b, i, hb, hi, paths, checked, all, size)

law cosigned_origins:
  for +input: Tx.TxIn
  for +m: C.Entries
  for +id: E.Octets
  for +pub: E.Octets
  for +raw: E.Octets
  for +rest: C.Entries
  for +script: E.Octets
  for +witness: E.Octets
  for +b: Nat
  for +i: Nat
  for hb: L.W32(b)
  for hi: L.W32(i)
  for paths: children(P.Entry{pub, raw} <> rest, b, i)
  for +ok: {Bool.and(M.distinct(K.keys(P.Entry{pub, raw} <> rest)),
    E.cosigned_input(input, m, id, W.derivation(W.OriginKey{False{}, pub, raw, script, witness, rest}, True{}),
      List.length(&2, P.Entry, P.Entry{pub, raw} <> rest), script)) == True{} : Bool}
  only_children(P.in.bip32_derivations(m), P.Entry{pub, raw} <> rest, b, i)

def cosigned_origins(input, m, id, pub, raw, rest, script, witness, b, i, hb, hi, paths, ok):
  +es : C.Entries = P.Entry{pub, raw} <> rest
  +unique = M.distinct(K.keys(es))
  +expected = W.derivation(W.OriginKey{False{}, pub, raw, script, witness, rest}, True{})
  +n = List.length(&2, P.Entry, es)
  +check = E.cosigned_input(input, m, id, expected, n, script)
  h = cosigned_package(input, m, id, expected, n, script, B.eq_true_of_and_right(unique, check, ok))
  input_origins(input, es, m, W.scripted(witness, 5n), id, script, b, i, hb, hi, paths, B.eq_true_of_and_left(unique, check, ok), h)
