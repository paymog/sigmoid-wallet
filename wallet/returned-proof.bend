import Base
import ./returned.bend as R
import ./preflight-proof.bend as PF
import ./multi-proof.bend as MP
import ./multi.bend as M
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as I
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def no(-T: Type, h: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, B.false_ne_true()(h))

# Each signature names the key and ends with SIGHASH_ALL.
def each(key: R.Octets, sigs: List<&2, P.PartialSig>) -> Type:
  match sigs:
    case Nil{}:
      Unit
    case Con{P.PartialSig{pk, sig}, rest}:
      {key == pk : List<&2, Nat>} & {R.last(sig, None{}) == Some{1n} : Maybe<&2, Nat>} & each(key, rest)

def keyed(key: Maybe<&2, R.Octets>, sigs: List<&2, P.PartialSig>) -> Type:
  match key sigs:
    case Some{k} Con{P.PartialSig{pk, sig}, rest}:
      each(k, P.PartialSig{pk, sig} <> rest)
    case _ _:
      Empty

def same_plan(a: Maybe<&2, Tx.Tx>, b: Maybe<&2, Tx.Tx>) -> Type:
  match a b:
    case Some{x} Some{y}:
      {Tx.serialize.legacy(x) == Tx.serialize.legacy(y) : List<&2, Nat>}
    case _ _:
      Empty

# Each signature is under a listed key and ends with SIGHASH_ALL.
def every(sigs: List<&2, P.PartialSig>, allowed: List<&2, R.Octets>) -> Type:
  match sigs:
    case Nil{}:
      Unit
    case Con{P.PartialSig{pk, sig}, rest}:
      {R.listed(pk, allowed) == True{} : Bool} & {R.last(sig, None{}) == Some{1n} : Maybe<&2, Nat>} & every(rest, allowed)

# At least k signers, no two of them equal, each a listed key.
def quorate(allowed: List<&2, R.Octets>, k: Nat, sigs: List<&2, P.PartialSig>) -> Type:
  {Nat.is_le(1n, k) == True{} : Bool} & {Nat.is_le(k, List.length(&2, R.Octets, R.sig_keys(sigs))) == True{} : Bool} & every(sigs, allowed) & MP.nodup(R.sig_keys(sigs))

def scripted(script: Maybe<&2, R.Octets>, s: List<&2, P.Entry>, r: List<&2, P.Entry>) -> Type:
  match script:
    case None{}:
      keyed(R.key(P.in.bip32_derivations(s)), P.in.partial_sigs(r))
    case Some{w}:
      quorate(R.keys(P.in.bip32_derivations(s)), R.threshold(w), P.in.partial_sigs(r))

# A Taproot key signature has no key field. Consensus checks it against the output key.
def witness(tap: Bool, +s: List<&2, P.Entry>, r: List<&2, P.Entry>) -> Type:
  match tap:
    case True{}:
      Unit
    case False{}:
      scripted(P.get(s, [5n]), s, r)

def checked(ss: List<&2, List<&2, P.Entry>>, rs: List<&2, List<&2, P.Entry>>) -> Type:
  match ss rs:
    case Nil{} Nil{}:
      Unit
    case Con{s, st} Con{r, rt}:
      witness(R.taproot(P.in.tap_bip32_derivations(s)), s, r) & checked(st, rt)
    case _ _:
      Empty

def accepted(saved: P.Psbt, returned: P.Psbt) -> Type:
  match saved returned:
    case P.Psbt{g1, i1, o1} P.Psbt{g2, i2, o2}:
      same_plan(P.tx(P.Psbt{g1, i1, o1}), P.tx(P.Psbt{g2, i2, o2})) & checked(i1, i2)

def flag_eq(+m: Maybe<&2, Nat>, h: {R.all_flag(m) == True{} : Bool}) -> {m == Some{1n} : Maybe<&2, Nat>}:
  match m:
    case None{}:
      no({None{} == Some{1n} : Maybe<&2, Nat>}, h)
    case Some{+n}:
      %N.eq_of_is_eq(n, 1n, h) : {Some{n} == Some{_} : Maybe<&2, Nat>}
      {==}

def all_each(+sigs: List<&2, P.PartialSig>, +key: R.Octets, +ok: {R.all_ecdsa(sigs, key) == True{} : Bool}) -> each(key, sigs):
  match sigs:
    case Nil{}:
      Unit{}
    case Con{P.PartialSig{+pk, +sig}, +rest}:
      +same = P.same(key, pk)
      +flag = R.all_flag(R.last(sig, None{}))
      +tail = R.all_ecdsa(rest, key)
      +first = B.eq_true_of_and_left(Bool.and(same, flag), tail, ok)
      (PF.equal(key, pk, B.eq_true_of_and_left(same, flag, first)), (flag_eq(R.last(sig, None{}), B.eq_true_of_and_right(same, flag, first)), all_each(rest, key, B.eq_true_of_and_right(Bool.and(same, flag), tail, ok))))

def signed_by_saved_key(+key: Maybe<&2, R.Octets>, +sigs: List<&2, P.PartialSig>, +ok: {R.plain(key, sigs) == True{} : Bool}) -> keyed(key, sigs):
  match key sigs:
    case Some{+k} Con{P.PartialSig{+pk, +sig}, +rest}:
      all_each(P.PartialSig{pk, sig} <> rest, k, ok)
    case Some{k} Nil{}:
      no(Empty, ok)
    case None{} Con{s, rest}:
      no(Empty, ok)
    case None{} Nil{}:
      no(Empty, ok)

def returned_plan(+a: Maybe<&2, Tx.Tx>, +b: Maybe<&2, Tx.Tx>, ok: {R.agree(a, b) == True{} : Bool}) -> same_plan(a, b):
  match a b:
    case Some{+x} Some{+y}:
      PF.agreement(x, y, ok)
    case Some{x} None{}:
      no(Empty, ok)
    case None{} Some{y}:
      no(Empty, ok)
    case None{} None{}:
      no(Empty, ok)

def listed_each(+sigs: List<&2, P.PartialSig>, +allowed: List<&2, R.Octets>, +h: {R.listed_all(sigs, allowed) == True{} : Bool}) -> every(sigs, allowed):
  match sigs:
    case Nil{}:
      Unit{}
    case Con{P.PartialSig{+pk, +sig}, +rest}:
      +named = R.listed(pk, allowed)
      +flag = R.all_flag(R.last(sig, None{}))
      +first = B.eq_true_of_and_left(Bool.and(named, flag), R.listed_all(rest, allowed), h)
      (B.eq_true_of_and_left(named, flag, first), (flag_eq(R.last(sig, None{}), B.eq_true_of_and_right(named, flag, first)), listed_each(rest, allowed, B.eq_true_of_and_right(Bool.and(named, flag), R.listed_all(rest, allowed), h))))

# Duplicate or unlisted signatures cannot meet the threshold: an accepted input has at least k
# signers, no two equal, each a key that the saved plan lists.
law threshold_admission:
  for +allowed: List<&2, R.Octets>
  for +k: Nat
  for +sigs: List<&2, P.PartialSig>
  for +ok: {R.quorum(allowed, k, sigs) == True{} : Bool}
  quorate(allowed, k, sigs)

def threshold_admission(allowed, k, sigs, ok):
  +signers = R.sig_keys(sigs)
  +a = Nat.is_le(1n, k)
  +b = Nat.is_le(k, List.length(&2, R.Octets, signers))
  +c = R.listed_all(sigs, allowed)
  +d = M.distinct(signers)
  +t = B.eq_true_of_and_right(a, Bool.and(b, Bool.and(c, d)), ok)
  +u = B.eq_true_of_and_right(b, Bool.and(c, d), t)
  (B.eq_true_of_and_left(a, Bool.and(b, Bool.and(c, d)), ok), (B.eq_true_of_and_left(b, Bool.and(c, d), t), (listed_each(sigs, allowed, B.eq_true_of_and_left(c, d, u)), MP.distinct_nodup(signers, B.eq_true_of_and_right(c, d, u)))))

def scripted_sound(+script: Maybe<&2, R.Octets>, +s: List<&2, P.Entry>, +r: List<&2, P.Entry>, +h: {R.keyed(script, s, r) == True{} : Bool}) -> scripted(script, s, r):
  match script:
    case None{}:
      signed_by_saved_key(R.key(P.in.bip32_derivations(s)), P.in.partial_sigs(r), h)
    case Some{+w}:
      threshold_admission(R.keys(P.in.bip32_derivations(s)), R.threshold(w), P.in.partial_sigs(r), h)

def signed_witness(+tap: Bool, +s: List<&2, P.Entry>, +r: List<&2, P.Entry>, h: {R.signed(tap, s, r) == True{} : Bool}) -> witness(tap, s, r):
  match tap:
    case True{}:
      Unit{}
    case False{}:
      scripted_sound(P.get(s, [5n]), s, r, B.eq_true_of_and_left(R.keyed(P.get(s, [5n]), s, r), Bool.not(P.is_some(R.Octets, P.in.tap_key_sig(r))), h))

def inputs_checked(+ss: List<&2, List<&2, P.Entry>>, +rs: List<&2, List<&2, P.Entry>>, +ok: {R.inputs(ss, rs) == True{} : Bool}) -> checked(ss, rs):
  match ss rs:
    case Nil{} Nil{}:
      Unit{}
    case Con{+s, +st} Con{+r, +rt}:
      +tap = R.taproot(P.in.tap_bip32_derivations(s))
      +mode = P.is_some(I.Mode, I.mode(tap, P.in.sighash_type(r)))
      +one = Bool.and(mode, R.signed(tap, s, r))
      (signed_witness(tap, s, r, B.eq_true_of_and_right(mode, R.signed(tap, s, r), B.eq_true_of_and_left(one, R.inputs(st, rt), ok))), inputs_checked(st, rt, B.eq_true_of_and_right(one, R.inputs(st, rt), ok)))
    case Nil{} Con{r, rt}:
      no(Empty, ok)
    case Con{s, st} Nil{}:
      no(Empty, ok)

# An accepted return has the saved transaction. Each ECDSA signature of a single-key input is under
# the one key that the saved plan lists, and it commits to every input and output. A multisig input
# has a quorum of distinct listed signers.
law returned_signatures:
  for +saved: P.Psbt
  for +returned: P.Psbt
  for +ok: {R.accept(saved, returned) == True{} : Bool}
  accepted(saved, returned)

def returned_signatures(saved, returned, ok):
  match saved returned:
    case P.Psbt{+g1, +i1, +o1} P.Psbt{+g2, +i2, +o2}:
      +plan = R.agree(P.tx(P.Psbt{g1, i1, o1}), P.tx(P.Psbt{g2, i2, o2}))
      (returned_plan(P.tx(P.Psbt{g1, i1, o1}), P.tx(P.Psbt{g2, i2, o2}), B.eq_true_of_and_left(plan, R.inputs(i1, i2), ok)), inputs_checked(i1, i2, B.eq_true_of_and_right(plan, R.inputs(i1, i2), ok)))

# The policy does not refuse everything: a signature under the saved key that ends with SIGHASH_ALL passes.
law accepts_saved_key:
  for +key: R.Octets
  for +sig: R.Octets
  for h: {R.last(sig, None{}) == Some{1n} : Maybe<&2, Nat>}
  {R.plain(Some{key}, [P.PartialSig{key, sig}]) == True{} : Bool}

def accepts_saved_key(key, sig, h):
  %Equal.sym(Maybe<&2, Nat>, R.last(sig, None{}), Some{1n}, h) : {Bool.and(Bool.and(P.same(key, key), R.all_flag(_)), True{}) == True{} : Bool}
  %Equal.sym(Bool, P.same(key, key), True{}, PF.refl(key)) : {Bool.and(Bool.and(_, True{}), True{}) == True{} : Bool}
  {==}
