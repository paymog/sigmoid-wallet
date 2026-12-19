import Base
import ./merge.bend as M
import ./returned.bend as R
import ./returned-proof.bend as RP
import ./preflight-proof.bend as PF
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as I
import bend-mathlib@0.8.0.0/bool.bend as B

def Entries() -> Data: List<&2, P.Entry>
def Sigs() -> Data: List<&2, P.PartialSig>
def Keys() -> Data: List<&2, R.Octets>
def Acc() -> Data: Maybe<&2, Entries>
def ResultMaps() -> Data: Maybe<&2, M.Maps>

def failed(+xs: Sigs, allowed: Keys) -> {M.add(xs, allowed, None{}) == None{} : Acc}:
  match xs:
    case Nil{}: {==}
    case Con{P.PartialSig{k, v}, t}: {==}

def split(+xs: Sigs, +ys: Sigs, +allowed: Keys, +acc: Acc) -> {M.add(List.append(&2, P.PartialSig, xs, ys), allowed, acc) == M.add(ys, allowed, M.add(xs, allowed, acc)) : Acc}:
  match xs acc:
    case Nil{} None{}: {==}
    case Nil{} Some{m}: {==}
    case Con{P.PartialSig{k, v}, t} None{}: Equal.sym(Acc, M.add(ys, allowed, None{}), None{}, failed(ys, allowed))
    case Con{P.PartialSig{+k, +v}, +t} Some{+m}:
      ok = Bool.and(R.listed(k, allowed), Bool.and(R.all_flag(R.last(v, None{})), Bool.not(M.conflict(P.get(m, 2n <> k), v))))
      split(t, ys, allowed, Bool.pick(Acc, ok, Some{P.in.add_partial_sig(m, k, v)}, None{}))

def blocked(+a: Bool, +b: Bool, +next: Entries) -> {Bool.pick(Acc, Bool.and(a, Bool.and(b, False{})), Some{next}, None{}) == None{} : Acc}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

law conflict_refusal:
  for +before: Sigs
  for +after: Sigs
  for +allowed: Keys
  for +initial: Entries
  for +m: Entries
  for +pk: R.Octets
  for +old: R.Octets
  for +sig: R.Octets
  for reached: {M.add(before, allowed, Some{initial}) == Some{m} : Acc}
  for held: {P.get(m, 2n <> pk) == Some{old} : Maybe<&2, R.Octets>}
  for different: {P.same(old, sig) == False{} : Bool}
  {M.add(List.append(&2, P.PartialSig, before, P.PartialSig{pk, sig} <> after), allowed, Some{initial}) == None{} : Acc}

def conflict_refusal(before, after, allowed, initial, m, pk, old, sig, reached, held, different):
  +rest : Sigs = P.PartialSig{pk, sig} <> after
  +a = R.listed(pk, allowed)
  +b = R.all_flag(R.last(sig, None{}))
  +next = P.in.add_partial_sig(m, pk, sig)
  %Equal.sym(Acc, M.add(List.append(&2, P.PartialSig, before, rest), allowed, Some{initial}), M.add(rest, allowed, M.add(before, allowed, Some{initial})), split(before, rest, allowed, Some{initial})) : {_ == None{} : Acc}
  %Equal.sym(Acc, M.add(before, allowed, Some{initial}), Some{m}, reached) : {M.add(rest, allowed, _) == None{} : Acc}
  %Equal.sym(Maybe<&2, R.Octets>, P.get(m, 2n <> pk), Some{old}, held) : {M.add(after, allowed, Bool.pick(Acc, Bool.and(a, Bool.and(b, Bool.not(M.conflict(_, sig)))), Some{next}, None{})) == None{} : Acc}
  %Equal.sym(Bool, P.same(old, sig), False{}, different) : {M.add(after, allowed, Bool.pick(Acc, Bool.and(a, Bool.and(b, Bool.not(Bool.not(_)))), Some{next}, None{})) == None{} : Acc}
  %Equal.sym(Acc, Bool.pick(Acc, Bool.and(a, Bool.and(b, False{})), Some{next}, None{}), None{}, blocked(a, b, next)) : {M.add(after, allowed, _) == None{} : Acc}
  failed(after, allowed)

def snoc(m: Entries, k: R.Octets, v: R.Octets) -> Entries:
  List.append(&2, P.Entry, m, [P.Entry{k, v}])

def write_result(found: Maybe<&2, R.Octets>, m: Entries, k: R.Octets, v: R.Octets) -> Entries:
  match found:
    case None{}: snoc(m, k, v)
    case Some{_}: m

def keep_head(+found: Maybe<&2, R.Octets>, +e: P.Entry, +t: Entries, +k: R.Octets, +v: R.Octets) -> {e <> write_result(found, t, k, v) == write_result(found, e <> t, k, v) : Entries}:
  match found:
    case None{}: {==}
    case Some{_}: {==}

def not_false(+b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: RP.no({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

def put_step(+b: Bool, +x: R.Octets, +y: R.Octets, +t: Entries, +k: R.Octets, +v: R.Octets, eq: {P.same(x, k) == b : Bool}, safe: {M.conflict(Bool.pick(Maybe<&2, R.Octets>, b, Some{y}, P.get(t, k)), v) == False{} : Bool}, ih: {M.conflict(P.get(t, k), v) == False{} : Bool} -> {P.put(t, k, v) == write_result(P.get(t, k), t, k, v) : Entries}) -> {Bool.pick(Entries, b, P.Entry{k, v} <> t, P.Entry{x, y} <> P.put(t, k, v)) == write_result(Bool.pick(Maybe<&2, R.Octets>, b, Some{y}, P.get(t, k)), P.Entry{x, y} <> t, k, v) : Entries}:
  match b:
    case True{}:
      %PF.equal(x, k, eq) : {P.Entry{_, v} <> t == P.Entry{x, y} <> t : Entries}
      %PF.equal(y, v, not_false(P.same(y, v), safe)) : {P.Entry{x, _} <> t == P.Entry{x, y} <> t : Entries}
      {==}
    case False{}:
      %Equal.sym(Entries, P.put(t, k, v), write_result(P.get(t, k), t, k, v), ih(safe)) : {P.Entry{x, y} <> _ == write_result(P.get(t, k), P.Entry{x, y} <> t, k, v) : Entries}
      keep_head(P.get(t, k), P.Entry{x, y}, t, k, v)

def put_ok(+m: Entries, +k: R.Octets, +v: R.Octets, h: {M.conflict(P.get(m, k), v) == False{} : Bool}) -> {P.put(m, k, v) == write_result(P.get(m, k), m, k, v) : Entries}:
  match m:
    case Nil{}: {==}
    case Con{P.Entry{+x, +y}, +t}:
      put_step(P.same(x, k), x, y, t, k, v, {==}, h, safe => put_ok(t, k, v, safe))

def project(+b: Bool, +k: R.Octets, +v: R.Octets, +xs: Entries) -> Sigs:
  P.partials(Bool.pick(Entries, b, P.Entry{k, v} <> xs, xs))

def project_step(+b: Bool, +k: R.Octets, +v: R.Octets, +xs: Entries, +ys: Entries, +s: P.PartialSig, h: {P.partials(xs) == List.append(&2, P.PartialSig, P.partials(ys), [s]) : Sigs}) -> {project(b, k, v, xs) == List.append(&2, P.PartialSig, project(b, k, v, ys), [s]) : Sigs}:
  match b:
    case False{}: h
    case True{}:
      %h : {P.PartialSig{P.keydata(k), v} <> P.partials(xs) == P.PartialSig{P.keydata(k), v} <> _ : Sigs}
      {==}

def project_append(+m: Entries, +pk: R.Octets, +sig: R.Octets) -> {P.in.partial_sigs(snoc(m, 2n <> pk, sig)) == List.append(&2, P.PartialSig, P.in.partial_sigs(m), [P.PartialSig{pk, sig}]) : Sigs}:
  match m:
    case Nil{}: {==}
    case Con{P.Entry{+k, +v}, +t}:
      project_step(P.typed(2n, k), k, v, P.of.type(2n, snoc(t, 2n <> pk, sig)), P.of.type(2n, t), P.PartialSig{pk, sig}, project_append(t, pk, sig))

def change(found: Maybe<&2, R.Octets>, m: Entries, pk: R.Octets, sig: R.Octets, next: Entries) -> Type:
  match found:
    case Some{old}: {old == sig : R.Octets} & {next == m : Entries}
    case None{}:
      {next == snoc(m, 2n <> pk, sig) : Entries} &
      {P.in.partial_sigs(next) == List.append(&2, P.PartialSig, P.in.partial_sigs(m), [P.PartialSig{pk, sig}]) : Sigs}

def changed(+found: Maybe<&2, R.Octets>, +m: Entries, +pk: R.Octets, +sig: R.Octets, +next: Entries, safe: {M.conflict(found, sig) == False{} : Bool}, +eq: {next == write_result(found, m, 2n <> pk, sig) : Entries}) -> change(found, m, pk, sig, next):
  match found:
    case Some{+old}: (PF.equal(old, sig, not_false(P.same(old, sig), safe)), eq)
    case None{}:
      (eq, (%Equal.sym(Entries, next, snoc(m, 2n <> pk, sig), eq) : {P.in.partial_sigs(_) == List.append(&2, P.PartialSig, P.in.partial_sigs(m), [P.PartialSig{pk, sig}]) : Sigs}; project_append(m, pk, sig)))

# Each step keeps the entire map or appends exactly the supplied signature.
def trace(xs: Sigs, allowed: Keys, m: Entries, out: Entries) -> Type:
  match xs:
    case Nil{}: {m == out : Entries}
    case Con{P.PartialSig{+k, +v}, t}:
      +next = P.in.add_partial_sig(m, k, v)
      {R.listed(k, allowed) == True{} : Bool} &
      {R.last(v, None{}) == Some{1n} : Maybe<&2, Nat>} &
      change(P.get(m, 2n <> k), m, k, v, next) & trace(t, allowed, next, out)

def impossible(-A: Data, -T: Type, +x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> T:
  RP.no(T, (%h : {False{} == P.is_some(A, _) : Bool}; {==}))

def unwrap(-A: Data, m: Maybe<&2, A>, x: A) -> A:
  match m:
    case None{}: x
    case Some{y}: y

def unbox(-A: Data, +x: A, +y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  %h : {x == unwrap(A, _, x) : A}
  {==}

def guard(-T: Type, +ok: Bool, +xs: Sigs, +allowed: Keys, +m: Entries, +out: Entries, h: {M.add(xs, allowed, Bool.pick(Acc, ok, Some{m}, None{})) == Some{out} : Acc}, use: {ok == True{} : Bool} -> {M.add(xs, allowed, Some{m}) == Some{out} : Acc} -> T) -> T:
  match ok:
    case True{}: use({==}, h)
    case False{}:
      impossible(Entries, T, out, (%failed(xs, allowed) : {_ == Some{out} : Acc}; h))

def safe_of(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: RP.no({True{} == False{} : Bool}, h)

law admission_preservation:
  for +xs: Sigs
  for +allowed: Keys
  for +m: Entries
  for +out: Entries
  for h: {M.add(xs, allowed, Some{m}) == Some{out} : Acc}
  trace(xs, allowed, m, out)

def admission_preservation(xs, allowed, m, out, h):
  match xs:
    case Nil{}: unbox(Entries, m, out, h)
    case Con{P.PartialSig{+k, +v}, +t}:
      +a = R.listed(k, allowed)
      +b = R.all_flag(R.last(v, None{}))
      +found = P.get(m, 2n <> k)
      +c = Bool.not(M.conflict(found, v))
      +next = P.in.add_partial_sig(m, k, v)
      guard(trace(P.PartialSig{k, v} <> t, allowed, m, out), Bool.and(a, Bool.and(b, c)), t, allowed, next, out, h, +ok => tail =>
        +bc = B.eq_true_of_and_right(a, Bool.and(b, c), ok)
        +safe = safe_of(M.conflict(found, v), B.eq_true_of_and_right(b, c, bc))
        (B.eq_true_of_and_left(a, Bool.and(b, c), ok), (RP.flag_eq(R.last(v, None{}), B.eq_true_of_and_left(b, c, bc)), (changed(found, m, k, v, next, safe, put_ok(m, 2n <> k, v, safe)), admission_preservation(t, allowed, next, out, tail)))))

law accepts_new_signature:
  for +allowed: Keys
  for +m: Entries
  for +pk: R.Octets
  for +sig: R.Octets
  for listed: {R.listed(pk, allowed) == True{} : Bool}
  for all: {R.last(sig, None{}) == Some{1n} : Maybe<&2, Nat>}
  for +fresh: {P.get(m, 2n <> pk) == None{} : Maybe<&2, R.Octets>}
  {M.add([P.PartialSig{pk, sig}], allowed, Some{m}) == Some{snoc(m, 2n <> pk, sig)} : Acc}

def accepts_new_signature(allowed, m, pk, sig, listed, all, fresh):
  +next = P.in.add_partial_sig(m, pk, sig)
  +out = snoc(m, 2n <> pk, sig)
  +found = P.get(m, 2n <> pk)
  %Equal.sym(Bool, R.listed(pk, allowed), True{}, listed) : {M.add([], allowed, Bool.pick(Acc, Bool.and(_, Bool.and(R.all_flag(R.last(sig, None{})), Bool.not(M.conflict(found, sig)))), Some{next}, None{})) == Some{out} : Acc}
  %Equal.sym(Maybe<&2, Nat>, R.last(sig, None{}), Some{1n}, all) : {M.add([], allowed, Bool.pick(Acc, Bool.and(R.all_flag(_), Bool.not(M.conflict(found, sig))), Some{next}, None{})) == Some{out} : Acc}
  %Equal.sym(Maybe<&2, R.Octets>, found, None{}, fresh) : {M.add([], allowed, Bool.pick(Acc, Bool.not(M.conflict(_, sig)), Some{next}, None{})) == Some{out} : Acc}
  %fresh : {Some{next} == Some{write_result(_, m, 2n <> pk, sig)} : Acc}
  %put_ok(m, 2n <> pk, sig, (%Equal.sym(Maybe<&2, R.Octets>, found, None{}, fresh) : {M.conflict(_, sig) == False{} : Bool}; {==})) : {Some{next} == Some{_} : Acc}
  {==}

def kind(+r: Entries) -> Bool:
  P.is_some(I.Mode, I.mode(False{}, P.in.sighash_type(r)))

def zipped(ss: M.Maps, acc: M.Maps, rs: M.Maps, out: M.Maps) -> Type:
  match ss acc rs out:
    case Nil{} Nil{} Nil{} Nil{}: Unit
    case Con{s, st} Con{a, at} Con{+r, rt} Con{o, ot}:
      {kind(r) == True{} : Bool} & trace(P.in.partial_sigs(r), R.keys(P.in.bip32_derivations(s)), a, o) & zipped(st, at, rt, ot)
    case _ _ _ _: Empty

def uncons(-T: M.Maps -> Type, +head: Acc, +tail: ResultMaps, +out: M.Maps, h: {M.cons(head, tail) == Some{out} : ResultMaps}, use: @o:Entries -> @ot:M.Maps -> {head == Some{o} : Acc} -> {tail == Some{ot} : ResultMaps} -> T(o <> ot)) -> T(out):
  match head tail:
    case None{} None{}: impossible(M.Maps, T(out), out, h)
    case None{} Some{t}: impossible(M.Maps, T(out), out, h)
    case Some{x} None{}: impossible(M.Maps, T(out), out, h)
    case Some{+x} Some{+t}:
      %unbox(M.Maps, x <> t, out, h) : T(_)
      use(x, t, {==}, {==})

law input_merge:
  for +ss: M.Maps
  for +acc: M.Maps
  for +rs: M.Maps
  for +out: M.Maps
  for h: {M.inputs(ss, acc, rs) == Some{out} : ResultMaps}
  zipped(ss, acc, rs, out)

def input_merge(ss, acc, rs, out, h):
  match ss acc rs:
    case Nil{} Nil{} Nil{}:
      %unbox(M.Maps, [], out, h) : zipped([], [], [], _)
      Unit{}
    case Nil{} Nil{} Con{r, rt}: impossible(M.Maps, zipped([], [], r <> rt, out), out, h)
    case Nil{} Con{a, at} Nil{}: impossible(M.Maps, zipped([], a <> at, [], out), out, h)
    case Nil{} Con{a, at} Con{r, rt}: impossible(M.Maps, zipped([], a <> at, r <> rt, out), out, h)
    case Con{s, st} Nil{} Nil{}: impossible(M.Maps, zipped(s <> st, [], [], out), out, h)
    case Con{s, st} Nil{} Con{r, rt}: impossible(M.Maps, zipped(s <> st, [], r <> rt, out), out, h)
    case Con{s, st} Con{a, at} Nil{}: impossible(M.Maps, zipped(s <> st, a <> at, [], out), out, h)
    case Con{+s, +st} Con{+a, +at} Con{+r, +rt}:
      +xs = P.in.partial_sigs(r)
      +allowed = R.keys(P.in.bip32_derivations(s))
      head = M.add(xs, allowed, Bool.pick(Acc, kind(r), Some{a}, None{}))
      uncons(o => zipped(s <> st, a <> at, r <> rt, o), head, M.inputs(st, at, rt), out, h, +o => +ot => one => rest =>
        guard(zipped(s <> st, a <> at, r <> rt, o <> ot), kind(r), xs, allowed, a, o, one, mode => added =>
          (mode, (admission_preservation(xs, allowed, a, o, added), input_merge(st, at, rt, ot, rest)))))

def agreed(+b: Bool, +ss: M.Maps, +acc: M.Maps, +rs: M.Maps, +out: M.Maps, h: {Bool.pick(Unit -> ResultMaps, b, _ => M.inputs(ss, acc, rs), _ => None{})(Unit{}) == Some{out} : ResultMaps}) -> {b == True{} : Bool} & zipped(ss, acc, rs, out):
  match b:
    case True{}: ({==}, input_merge(ss, acc, rs, out, h))
    case False{}: impossible(M.Maps, {False{} == True{} : Bool} & zipped(ss, acc, rs, out), out, h)

def maps(p: P.Psbt) -> M.Maps:
  P.Psbt{_, ins, _} = p
  ins

law plan_merge:
  for +saved: P.Psbt
  for +acc: M.Maps
  for +returned: P.Psbt
  for +out: M.Maps
  for h: {M.merge(saved, acc, returned) == Some{out} : ResultMaps}
  {R.agree(P.tx(saved), P.tx(returned)) == True{} : Bool} & zipped(maps(saved), acc, maps(returned), out)

def plan_merge(saved, acc, returned, out, h):
  match saved returned:
    case P.Psbt{+g, +ss, +os} P.Psbt{+g2, +rs, +os2}:
      agreed(R.agree(P.tx(P.Psbt{g, ss, os}), P.tx(P.Psbt{g2, rs, os2})), ss, acc, rs, out, h)
