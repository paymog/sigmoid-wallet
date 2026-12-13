import Base
import bend-mathlib@0.8.0.0/string.bend as MStr
import ./policy.bend as Policy
import ./LAWS.bend as Laws
import ./frame-proof.bend as Frame
import bend-mathlib@0.8.0.0/bool.bend as B

def denied(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def contradiction(+yes: {False{} == True{} : Bool}) -> Empty:
  %yes : denied(_)
  Unit{}

def Laws.only_approved(mode, expected, yes):
  match mode:
    case Policy.Review{}:
      Empty.absurd({Policy.Review{} == Policy.Sign{expected} : Policy.Mode}, contradiction(yes))
    case Policy.Sign{+code}:
      %MStr.eq_of_eq_true(code, expected, yes) : {Policy.Sign{code} == Policy.Sign{_} : Policy.Mode}
      {==}

def Laws.every_approved(code):
  MStr.eq_refl(code)

def unique(+a: Policy.Request, +b: Policy.Request, +left: {Policy.valid(a) == True{} : Bool}, +right: {Policy.valid(b) == True{} : Bool}, +eq: {Policy.frame(a) == Policy.frame(b) : String}) ->
  {a == b : Policy.Request}:
  Equal.trans(Policy.Request, a, Frame.read(Policy.frame(a)), b,
    Equal.sym(Policy.Request, Frame.read(Policy.frame(a)), a, Frame.recover(a, left)),
    Equal.trans(Policy.Request, Frame.read(Policy.frame(a)), Frame.read(Policy.frame(b)), b,
      Equal.cong(String, Policy.Request, x => Frame.read(x), Policy.frame(a), Policy.frame(b), eq),
      Frame.recover(b, right)))

def Laws.substitution_requires_collision(digest, reviewed, submitted, left, right, changed, accepted):
  (same => changed(unique(reviewed, submitted, left, right, same)),
   MStr.eq_of_eq_true(digest(Policy.frame(reviewed)), digest(Policy.frame(submitted)), accepted))

def unpack(+r: Policy.Request, +ok: {Policy.encodable(r) == True{} : Bool}) ->
  {Frame.read(Policy.octets(r)) == r : Policy.Request}:
  +same = String.eq(Policy.octets(r), Policy.frame(r))
  +eq = MStr.eq_of_eq_true(Policy.octets(r), Policy.frame(r), B.eq_true_of_and_right(Policy.valid(r), same, ok))
  Equal.trans(Policy.Request, Frame.read(Policy.octets(r)), Frame.read(Policy.frame(r)), r,
    Equal.cong(String, Policy.Request, s => Frame.read(s), Policy.octets(r), Policy.frame(r), eq),
    Frame.recover(r, B.eq_true_of_and_left(Policy.valid(r), same, ok)))

def Laws.packed_injective(a, b, left, right, same):
  Equal.trans(Policy.Request, a, Frame.read(Policy.octets(a)), b,
    Equal.sym(Policy.Request, Frame.read(Policy.octets(a)), a, unpack(a, left)),
    Equal.trans(Policy.Request, Frame.read(Policy.octets(a)), Frame.read(Policy.octets(b)), b,
      Equal.cong(String, Policy.Request, x => Frame.read(x), Policy.octets(a), Policy.octets(b), same),
      unpack(b, right)))

def Laws.packed_substitution(digest, a, b, left, right, changed, yes):
  (same => changed(Laws.packed_injective(a, b, left, right, same)),
   MStr.eq_of_eq_true(digest(Policy.packed(a)), digest(Policy.packed(b)), yes))
