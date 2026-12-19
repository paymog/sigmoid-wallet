import Base
import ./rules.bend as R
import ./rules-proof.bend as RP
import ./second.bend as D
import ../policy.bend as P
import ../frame-proof.bend as Frame
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as S

law threshold_exactly:
  for +r: R.Rules
  for +id: String
  for +name: String
  for +action: R.Action
  for +rs: R.Recipients
  for +pay: R.Units
  for +daily: R.Units
  for +s: String
  for +total: Word(256n)
  for +w: Word(256n)
  for +hit: {R.find(r, id) == Some{R.Asset{name, action, rs, pay, daily, s}} : Maybe<&2, R.Asset>}
  for +enabled: {String.eq(s, "-") == False{} : Bool}
  for +read: {R.limit(s) == Some{w} : Maybe<&2, Word(256n)>}
  {D.required(r, id, total) == Some{Nat.is_lt(Word.to_nat(256n, w), Word.to_nat(256n, total))} : Maybe<&2, Bool>}

def threshold_exactly(r, id, name, action, rs, pay, daily, s, total, w, hit, enabled, read):
  +want : Maybe<&2, Bool> = Some{Nat.is_lt(Word.to_nat(256n, w), Word.to_nat(256n, total))}
  %Equal.sym(Maybe<&2, R.Asset>, R.find(r, id), Some{R.Asset{name, action, rs, pay, daily, s}}, hit) : {D.threshold(_, total) == want : Maybe<&2, Bool>}
  %Equal.sym(Bool, String.eq(s, "-"), False{}, enabled) : {Bool.pick(Unit -> Maybe<&2, Bool>, _, u => Some{False{}}, u => D.above(R.limit(s), total))(Unit{}) == want : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Word(256n)>, R.limit(s), Some{w}, read) : {D.above(_, total) == want : Maybe<&2, Bool>}
  Equal.cong(Cmp, Maybe<&2, Bool>, c => Some{Cmp.is_lt(c)}, Word.cmp(256n, w, total), Nat.cmp(Word.to_nat(256n, w), Word.to_nat(256n, total)), L.word_cmp_nat(256n, w, total))

def empty(xs: RP.Lines) -> Bool:
  List.is_empty(&2, String, xs)

def conditions(a: Bool, b: Bool, c: Bool, d: Bool) -> Bool:
  Bool.and(a, Bool.and(b, Bool.and(c, d)))

def all_four(+a: Bool, +b: Bool, +c: Bool, +d: Bool) ->
  {empty(D.require(a, "self-approval refused", D.require(b, "second approval code mismatch", D.require(c, "second approval expired or more than seven days ahead", D.require(d, "invalid second approval signature", []))))) == conditions(a, b, c, d) : Bool}:
  match a b c d:
    case False{} _ _ _:
      {==}
    case True{} False{} _ _:
      {==}
    case True{} True{} False{} _:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

def timely(+now: Nat, end: Maybe<&2, Nat>) -> Bool:
  match end:
    case None{}:
      False{}
    case Some{+t}:
      Bool.and(Nat.is_le(now, t), Nat.is_le(t, Nat.add(now, 604800n)))

def time_exact(+now: Nat, +end: Maybe<&2, Nat>) -> {D.current(now, end) == timely(now, end) : Bool}:
  match end:
    case None{}:
      {==}
    case Some{_}:
      {==}

def permits(need: Maybe<&2, Bool>, key: Maybe<&2, String>, code: String, now: Nat, own: String, found: Maybe<&2, D.Attestation>, verified: Bool) -> Bool:
  match need:
    case None{}:
      False{}
    case Some{False{}}:
      True{}
    case Some{True{}}:
      match key found:
        case Some{pk} Some{D.Attestation{challenge, expiry, _}}:
          conditions(Bool.not(String.eq(pk, own)), String.eq(challenge, code), timely(now, Nat.read(expiry)), verified)
        case _ _:
          False{}

def exact(+need: Maybe<&2, Bool>, +key: Maybe<&2, String>, +code: String, +now: Nat, +own: String, +found: Maybe<&2, D.Attestation>, +verified: Bool) ->
  {empty(D.check(need, key, code, now, own, found, verified)) == permits(need, key, code, now, own, found, verified) : Bool}:
  match need:
    case None{}:
      {==}
    case Some{False{}}:
      {==}
    case Some{True{}}:
      match key found:
        case None{} _:
          {==}
        case Some{_} None{}:
          {==}
        case Some{+pk} Some{D.Attestation{+challenge, +expiry, _}}:
          +a = Bool.not(String.eq(pk, own))
          +b = String.eq(challenge, code)
          +end = Nat.read(expiry)
          %time_exact(now, end) : {empty(D.check(Some{True{}}, Some{pk}, code, now, own, Some{D.Attestation{challenge, expiry, ""}}, verified)) == conditions(a, b, _, verified) : Bool}
          all_four(a, b, D.current(now, end), verified)

law allowed_exactly:
  for +r: R.Rules
  for +id: String
  for +total: Word(256n)
  for +code: String
  for +now: Nat
  for +own: String
  for +found: Maybe<&2, D.Attestation>
  for +verified: Bool
  {empty(D.decide(r, id, total, code, now, own, found, verified)) == permits(D.required(r, id, total), R.approver(r), code, now, own, found, verified) : Bool}

def allowed_exactly(r, id, total, code, now, own, found, verified):
  exact(D.required(r, id, total), R.approver(r), code, now, own, found, verified)

law self_refused:
  for +own: String
  for +code: String
  for +now: Nat
  for +found: Maybe<&2, D.Attestation>
  for +ok: Bool
  {empty(D.check(Some{True{}}, Some{own}, code, now, own, found, ok)) == False{} : Bool}

def self_refused(own, code, now, found, ok):
  match found:
    case None{}:
      {==}
    case Some{D.Attestation{+challenge, +expiry, +signature}}:
      +a : Maybe<&2, D.Attestation> = Some{D.Attestation{challenge, expiry, signature}}
      +need : Maybe<&2, Bool> = Some{True{}}
      +key : Maybe<&2, String> = Some{own}
      %Equal.sym(Bool, empty(D.check(need, key, code, now, own, a, ok)), permits(need, key, code, now, own, a, ok), exact(need, key, code, now, own, a, ok)) : {_ == False{} : Bool}
      %S.eq_refl_sym(own) : {conditions(Bool.not(_), String.eq(challenge, code), timely(now, Nat.read(expiry)), ok) == False{} : Bool}
      {==}

def recover(s: String) -> Frame.Line:
  Frame.split(R.drop(18n, s))

law message_injective:
  for +x: String
  for +y: String
  for +a: String
  for +b: String
  for +left: {P.field(x) == True{} : Bool}
  for +right: {P.field(y) == True{} : Bool}
  for +same: {D.message(x, a) == D.message(y, b) : String}
  {Frame.Line{x, a} == Frame.Line{y, b} : Frame.Line}

def message_injective(x, y, a, b, left, right, same):
  Equal.trans(Frame.Line, Frame.Line{x, a}, recover(D.message(x, a)), Frame.Line{y, b},
    Equal.sym(Frame.Line, recover(D.message(x, a)), Frame.Line{x, a}, Frame.split_ok(x, a, left)),
    Equal.trans(Frame.Line, recover(D.message(x, a)), recover(D.message(y, b)), Frame.Line{y, b},
      Equal.cong(String, Frame.Line, recover, D.message(x, a), D.message(y, b), same), Frame.split_ok(y, b, right)))

law roundtrip:
  for +a: D.Attestation
  for +ok: {D.valid(a) == True{} : Bool}
  for +safe: {R.safe(D.lines(a)) == True{} : Bool}
  {D.parse(D.show(a)) == Some{a} : Maybe<&2, D.Attestation>}

def roundtrip(a, ok, safe):
  match a:
    case D.Attestation{+code, +expiry, +signature}:
      +v : D.Attestation = D.Attestation{code, expiry, signature}
      +s = D.show(v)
      +ls = D.lines(v)
      +joined = RP.nonempty(ls, safe, {==})
      %Equal.sym(RP.Lines, String.lines(s), ls, joined) : {D.verify(D.decode(_), s) == Some{v} : Maybe<&2, D.Attestation>}
      %Equal.sym(Bool, D.valid(v), True{}, ok) : {D.accept(Bool.and(_, String.eq(s, s)), v) == Some{v} : Maybe<&2, D.Attestation>}
      %S.eq_refl_sym(s) : {D.accept(_, v) == Some{v} : Maybe<&2, D.Attestation>}
      {==}

def evidence(m: Maybe<&2, D.Attestation>, s: String) -> Type:
  match m:
    case None{}:
      Unit
    case Some{a}:
      {D.show(a) == s : String}

def accepted(ok: Bool, +a: D.Attestation, +s: String, +e: {Bool.and(D.valid(a), String.eq(D.show(a), s)) == ok : Bool}) -> evidence(D.accept(ok, a), s):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      S.eq_of_eq_true(D.show(a), s, B.eq_true_of_and_right(D.valid(a), String.eq(D.show(a), s), e))

def verified(+m: Maybe<&2, D.Attestation>, +s: String) -> evidence(D.verify(m, s), s):
  match m:
    case None{}:
      Unit{}
    case Some{+a}:
      accepted(Bool.and(D.valid(a), String.eq(D.show(a), s)), a, s, {==})

law canonical:
  for +s: String
  for +a: D.Attestation
  for +parsed: {D.parse(s) == Some{a} : Maybe<&2, D.Attestation>}
  {D.show(a) == s : String}

def canonical(s, a, parsed):
  %parsed : evidence(_, s)
  verified(D.decode(String.lines(s)), s)
