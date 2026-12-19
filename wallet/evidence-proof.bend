import Base
import ./evidence.bend as E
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

# An accepted multisig input has its parent, every expected cosigner origin and the witness script, no other key, and it spends the expected script.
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
