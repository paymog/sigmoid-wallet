import Base
import ./policy.bend as P
import ./spend/decision.bend as G
import ./spend/decision-proof.bend as Check
import ./spend/facts.bend as F
import ./spend/rules.bend as R
import ./spend/ledger.bend as Ledger
import ./LAWS.bend as L
import ./PROOF.bend as Proof
import ./frame-proof.bend as Frame
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as S

def first_line(r: P.Request) -> Frame.Line:
  P.Request{_, _, text} = r
  Frame.split(text)

law rules_binding:
  for +scope: String
  for +signer: String
  for +text: String
  for +x: String
  for +y: String
  for +valid: {Bool.and(P.field(scope), P.field(signer)) == True{} : Bool}
  for +left: {P.field(x) == True{} : Bool}
  for +right: {P.field(y) == True{} : Bool}
  for different: {x == y : String} -> Empty
  {P.frame(P.bound(scope, signer, text, x)) == P.frame(P.bound(scope, signer, text, y)) : String} -> Empty

def line_value(l: Frame.Line) -> String:
  Frame.Line{x, _} = l
  x

def rules_binding(scope, signer, text, x, y, valid, left, right, different):
  +a = P.bound(scope, signer, text, x)
  +b = P.bound(scope, signer, text, y)
  same =>
    +eq = Equal.cong(P.Request, Frame.Line, first_line, a, b, Proof.unique(a, b, valid, valid, same))
    +lines = Equal.trans(Frame.Line, Frame.Line{x, text}, first_line(a), Frame.Line{y, text},
      Equal.sym(Frame.Line, first_line(a), Frame.Line{x, text}, Frame.split_ok(x, text, left)),
      Equal.trans(Frame.Line, first_line(a), first_line(b), Frame.Line{y, text}, eq, Frame.split_ok(y, text, right)))
    different(Equal.cong(Frame.Line, String, line_value, Frame.Line{x, text}, Frame.Line{y, text}, lines))

def signs(~digest: Bytes.Bytes -> String, +r: P.Request, mode: P.Mode) -> Bool:
  P.authorize(Bool, r, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, _ => True{})

def sent(ok: Bool, mode: P.Mode, code: String) -> {P.dispatch(Bool, ok, mode, code, _ => False{}, _ => False{}, _ => True{}) == ok : Bool}:
  match ok mode:
    case False{} P.Review{}:
      {==}
    case False{} P.Sign{_}:
      {==}
    case True{} _:
      {==}

def decision(~digest: Bytes.Bytes -> String, +valid: Bool, +r: P.Request, +mode: P.Mode) ->
  {P.start(Bool, valid, r, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, _ => True{}) == Bool.and(valid, P.permits(mode, digest(P.packed(r)))) : Bool}:
  match valid:
    case False{}:
      {==}
    case True{}:
      +code = digest(P.packed(r))
      sent(P.permits(mode, code), mode, code)

law signs_exactly:
  for ~digest: Bytes.Bytes -> String
  for +r: P.Request
  for +mode: P.Mode
  {signs(digest, r, mode) == Bool.and(P.valid_input(r), P.permits(mode, digest(P.packed(r)))) : Bool}

def signs_exactly(digest, r, mode):
  decision(digest, P.valid_input(r), r, mode)

law review_then_sign:
  for ~digest: Bytes.Bytes -> String
  for +r: P.Request
  for +valid: {P.valid_input(r) == True{} : Bool}
  for -A: Type
  for -reject: String -> A
  for -publish: String -> A
  for -send: Unit -> A
  {P.authorize(A, r, P.Review{}, b => next => next(digest(b)), reject, publish, send) == publish(digest(P.packed(r))) : A} &
  {P.authorize(A, r, P.Sign{digest(P.packed(r))}, b => next => next(digest(b)), reject, publish, send) == send(Unit{}) : A}

def review_then_sign(digest, r, valid, A, reject, publish, send):
  +code = digest(P.packed(r))
  +mode : P.Mode = P.Sign{code}
  +ok = Equal.sym(Bool, P.valid_input(r), True{}, valid)
  (%ok : {P.start(A, _, r, P.Review{}, b => next => next(digest(b)), reject, publish, send) == publish(code) : A}
   {==},
   %ok : {P.start(A, _, r, mode, b => next => next(digest(b)), reject, publish, send) == send(Unit{}) : A}
   %S.eq_refl_sym(code) : {P.dispatch(A, _, mode, code, reject, publish, send) == send(Unit{}) : A}
   {==})

def encodable(+r: P.Request, +ok: {P.valid_input(r) == True{} : Bool}) -> {P.encodable(r) == True{} : Bool}:
  match r:
    case P.Request{+scope, +signer, +text}:
      B.eq_true_of_and_right(P.ascii(text), P.encodable(P.Request{scope, signer, text}), ok)

law same_request:
  for ~digest: Bytes.Bytes -> String
  for +a: P.Request
  for +b: P.Request
  for +reviewed: {P.valid_input(a) == True{} : Bool}
  for +signed: {signs(digest, b, P.Sign{digest(P.packed(a))}) == True{} : Bool}
  for distinct_hashes: {digest(P.packed(a)) == digest(P.packed(b)) : String} -> {P.octets(a) == P.octets(b) : String}
  {a == b : P.Request}

def same_request(digest, a, b, reviewed, signed, distinct_hashes):
  +x = digest(P.packed(a))
  +y = digest(P.packed(b))
  +both = Equal.trans(Bool, Bool.and(P.valid_input(b), String.eq(x, y)), signs(digest, b, P.Sign{x}), True{},
    Equal.sym(Bool, signs(digest, b, P.Sign{x}), Bool.and(P.valid_input(b), String.eq(x, y)), signs_exactly(digest, b, P.Sign{x})), signed)
  L.packed_injective(a, b, encodable(a, reviewed), encodable(b, B.eq_true_of_and_left(P.valid_input(b), String.eq(x, y), both)),
    distinct_hashes(S.eq_of_eq_true(x, y, B.eq_true_of_and_right(P.valid_input(b), String.eq(x, y), both))))

def prefix(+x: String, +tail: String) -> {String.take(x ++ tail, String.length(x)) == x : String}:
  match x:
    case SNil{}:
      match tail:
        case SNil{}:
          {==}
        case SCon{_, _}:
          {==}
    case SCon{+c, +xs}:
      Equal.cong(String, String, s => SCon{c, s}, String.take(xs ++ tail, String.length(xs)), xs, prefix(xs, tail))

def take(size: Maybe<&2, Nat>, body: String) -> String:
  match size:
    case None{}:
      ""
    case Some{n}:
      String.take(body, n)

def extract(l: Frame.Line) -> String:
  Frame.Line{size, body} = l
  take(Nat.read(size), body)

def payload(l: Frame.Line) -> String:
  Frame.Line{_, rest} = l
  extract(Frame.split(rest))

def readable(+x: String) -> Type:
  {P.field(Nat.show(String.length(x))) == True{} : Bool} & {Nat.read(Nat.show(String.length(x))) == Some{String.length(x)} : Maybe<&2, Nat>}

def recover(+hash: String, +x: String, +text: String, +ok: {P.field(hash) == True{} : Bool}, valid: readable(x)) ->
  {payload(Frame.split(hash ++ ("\n" ++ G.record(x, text)))) == x : String}:
  (field, parsed) = valid
  +size = Nat.show(String.length(x))
  +body = x ++ text
  +s = G.record(x, text)
  %Equal.sym(Frame.Line, Frame.split(hash ++ ("\n" ++ s)), Frame.Line{hash, s}, Frame.split_ok(hash, s, ok)) : {payload(_) == x : String}
  %Equal.sym(Frame.Line, Frame.split(s), Frame.Line{size, body}, Frame.split_ok(size, body, field)) : {extract(_) == x : String}
  %Equal.sym(Maybe<&2, Nat>, Nat.read(size), Some{String.length(x)}, parsed) : {take(_, body) == x : String}
  prefix(x, text)

law facts_binding:
  for +scope: String
  for +signer: String
  for +hash: String
  for +a: F.Facts
  for +b: F.Facts
  for +own: String
  for +ps: Ledger.Points
  for +qs: Ledger.Points
  for +x: String
  for +y: String
  for +valid: {Bool.and(P.field(scope), P.field(signer)) == True{} : Bool}
  for +field: {P.field(hash) == True{} : Bool}
  for left: readable(F.show(a))
  for right: readable(F.show(b))
  for same: {P.frame(G.bound(Some{G.Evidence{a, own, ps}}, scope, signer, x, hash)) == P.frame(G.bound(Some{G.Evidence{b, own, qs}}, scope, signer, y, hash)) : String}
  {F.show(a) == F.show(b) : String}

def facts_binding(scope, signer, hash, a, b, own, ps, qs, x, y, valid, field, left, right, same):
  +u = G.bound(Some{G.Evidence{a, own, ps}}, scope, signer, x, hash)
  +v = G.bound(Some{G.Evidence{b, own, qs}}, scope, signer, y, hash)
  +eq = Equal.cong(P.Request, String, r => payload(first_line(r)), u, v, Proof.unique(u, v, valid, valid, same))
  Equal.trans(String, F.show(a), payload(first_line(u)), F.show(b),
    Equal.sym(String, payload(first_line(u)), F.show(a), recover(hash, F.show(a), x, field, left)),
    Equal.trans(String, payload(first_line(u)), payload(first_line(v)), F.show(b), eq, recover(hash, F.show(b), y, field, right)))

def permitted(+errors: G.Reasons, +out: Ledger.Outcome) -> Bool:
  Bool.and(Check.empty(errors), Check.accepted(out))

def callback(+xs: G.Reasons) -> {G.dispatch(Bool, xs, _ => False{}, _ => True{}) == Check.empty(xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def selected(+ok: Bool, +mode: P.Mode, +code: String, +errors: G.Reasons, +out: Ledger.Outcome) ->
  {P.dispatch(Bool, ok, mode, code, _ => False{}, _ => False{}, _ => G.dispatch(Bool, G.finish(out, errors), _ => False{}, _ => True{})) == Bool.and(ok, permitted(errors, out)) : Bool}:
  match ok mode:
    case False{} P.Review{}:
      {==}
    case False{} P.Sign{_}:
      {==}
    case True{} _:
      +xs = G.finish(out, errors)
      Equal.trans(Bool, G.dispatch(Bool, xs, _ => False{}, _ => True{}), Check.empty(xs), permitted(errors, out), callback(xs), Check.reserved_exactly(out, errors))

def enrolled(~digest: Bytes.Bytes -> String, +valid: Bool, +r: P.Request, +mode: P.Mode, +errors: G.Reasons, +out: Ledger.Outcome) ->
  {P.start(Bool, valid, r, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, _ => G.dispatch(Bool, G.finish(out, errors), _ => False{}, _ => True{})) == Bool.and(valid, Bool.and(P.permits(mode, digest(P.packed(r))), permitted(errors, out))) : Bool}:
  match valid:
    case False{}:
      {==}
    case True{}:
      +code = digest(P.packed(r))
      selected(P.permits(mode, code), mode, code, errors, out)

law enrolled_exactly:
  for ~digest: Bytes.Bytes -> String
  for +r: P.Request
  for +mode: P.Mode
  for +errors: G.Reasons
  for +out: Ledger.Outcome
  {G.authorize(Bool, r, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, next => next(errors)(out), _ => False{}, _ => True{}) == Bool.and(P.valid_input(r), Bool.and(P.permits(mode, digest(P.packed(r))), permitted(errors, out))) : Bool}

def enrolled_exactly(digest, r, mode, errors, out):
  enrolled(digest, P.valid_input(r), r, mode, errors, out)

def checked(e: Maybe<&2, G.Evidence>, r: R.Rules, ctx: G.Context) -> G.Reasons:
  G.check(G.Reasons, e, r, errors => errors, _ => _ => _ => f => f(ctx))

law spending_exactly:
  for ~digest: Bytes.Bytes -> String
  for +request: P.Request
  for +mode: P.Mode
  for +e: Maybe<&2, G.Evidence>
  for +r: R.Rules
  for +ctx: G.Context
  for +out: Ledger.Outcome
  {G.authorize(Bool, request, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, next => next(checked(e, r, ctx))(out), _ => False{}, _ => True{}) == Bool.and(P.valid_input(request), Bool.and(P.permits(mode, digest(P.packed(request))), Bool.and(Check.permitted(e, r, ctx), Check.accepted(out)))) : Bool}

def spending_exactly(digest, request, mode, e, r, ctx, out):
  +xs = checked(e, r, ctx)
  +input = P.valid_input(request)
  +match_code = P.permits(mode, digest(P.packed(request)))
  %Check.checks_exactly(e, r, ctx) : {G.authorize(Bool, request, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, next => next(xs)(out), _ => False{}, _ => True{}) == Bool.and(input, Bool.and(match_code, Bool.and(_, Check.accepted(out)))) : Bool}
  enrolled_exactly(digest, request, mode, xs, out)

def delta(out: Ledger.Outcome, +xs: Ledger.Entries, +entry: Ledger.Entry) -> Type:
  match out:
    case Ledger.Refuse{_}:
      Empty
    case Ledger.Append{}:
      {Ledger.apply(Ledger.Append{}, xs, entry) == entry <> xs : Ledger.Entries}
    case Ledger.Duplicate{}:
      {Ledger.apply(Ledger.Duplicate{}, xs, entry) == xs : Ledger.Entries}

def applied(+out: Ledger.Outcome, +xs: Ledger.Entries, +entry: Ledger.Entry, +ok: {Check.accepted(out) == True{} : Bool}) -> delta(out, xs, entry):
  match out:
    case Ledger.Refuse{_}:
      Proof.contradiction(ok)
    case Ledger.Append{}:
      {==}
    case Ledger.Duplicate{}:
      {==}

law signed_step:
  for ~digest: Bytes.Bytes -> String
  for +request: P.Request
  for +mode: P.Mode
  for +errors: G.Reasons
  for +xs: Ledger.Entries
  for +cap: Word(256n)
  for +budget: Word(256n)
  for +entry: Ledger.Entry
  for +sent: {G.authorize(Bool, request, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, next => next(errors)(Ledger.reserve(xs, cap, budget, entry)), _ => False{}, _ => True{}) == True{} : Bool}
  delta(Ledger.reserve(xs, cap, budget, entry), xs, entry)

def signed_step(digest, request, mode, errors, xs, cap, budget, entry, sent):
  +out = Ledger.reserve(xs, cap, budget, entry)
  +input = P.valid_input(request)
  +match_code = P.permits(mode, digest(P.packed(request)))
  +ok = permitted(errors, out)
  +all = Equal.trans(Bool, Bool.and(input, Bool.and(match_code, ok)),
    G.authorize(Bool, request, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, next => next(errors)(out), _ => False{}, _ => True{}), True{},
    Equal.sym(Bool, G.authorize(Bool, request, mode, b => next => next(digest(b)), _ => False{}, _ => False{}, next => next(errors)(out), _ => False{}, _ => True{}), Bool.and(input, Bool.and(match_code, ok)), enrolled_exactly(digest, request, mode, errors, out)), sent)
  +both = B.eq_true_of_and_right(input, Bool.and(match_code, ok), all)
  applied(out, xs, entry, B.eq_true_of_and_right(Check.empty(errors), Check.accepted(out), B.eq_true_of_and_right(match_code, ok, both)))
