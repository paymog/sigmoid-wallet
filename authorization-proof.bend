import Base
import ./policy.bend as P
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
