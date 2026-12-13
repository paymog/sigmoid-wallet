import Base
import ./policy.bend as Policy
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

law only_approved:
  for +mode: Policy.Mode
  for +expected: String
  for yes: {Policy.permits(mode, expected) == True{} : Bool}
  {mode == Policy.Sign{expected} : Policy.Mode}

law every_approved:
  for +code: String
  {Policy.permits(Policy.Sign{code}, code) == True{} : Bool}

# Without valid, ("x\ny", "z", "") and ("x", "y", "z\n") have identical frames.
law substitution_requires_collision:
  for ~digest: String -> String
  for +reviewed: Policy.Request
  for +submitted: Policy.Request
  for left: {Policy.valid(reviewed) == True{} : Bool}
  for right: {Policy.valid(submitted) == True{} : Bool}
  for changed: {reviewed == submitted : Policy.Request} -> Empty
  for accepted: {Policy.permits(Policy.Sign{digest(Policy.frame(reviewed))}, digest(Policy.frame(submitted))) == True{} : Bool}
  ({Policy.frame(reviewed) == Policy.frame(submitted) : String} -> Empty) & {digest(Policy.frame(reviewed)) == digest(Policy.frame(submitted)) : String}

# Chr{321} packs as 'A'. Delimiter checks alone cannot protect the byte boundary.
law packed_injective:
  for +a: Policy.Request
  for +b: Policy.Request
  for left: {Policy.encodable(a) == True{} : Bool}
  for right: {Policy.encodable(b) == True{} : Bool}
  for same: {Policy.octets(a) == Policy.octets(b) : String}
  {a == b : Policy.Request}

law packed_substitution:
  for ~digest: Bytes.Bytes -> String
  for +a: Policy.Request
  for +b: Policy.Request
  for left: {Policy.encodable(a) == True{} : Bool}
  for right: {Policy.encodable(b) == True{} : Bool}
  for changed: {a == b : Policy.Request} -> Empty
  for yes: {Policy.permits(Policy.Sign{digest(Policy.packed(a))}, digest(Policy.packed(b))) == True{} : Bool}
  ({Policy.octets(a) == Policy.octets(b) : String} -> Empty) & {digest(Policy.packed(a)) == digest(Policy.packed(b)) : String}

def outcome(-A: Type, valid: Bool, mode: Policy.Mode, +expected: String, reject: String -> A, publish: String -> A, send: Unit -> A) -> A:
  match valid mode:
    case False{} _:
      reject("Invalid review frame")
    case True{} Policy.Review{}:
      publish(expected)
    case True{} Policy.Sign{code}:
      Bool.pick(Unit -> A, String.eq(code, expected), send, _ => reject("Approval mismatch. Review this request again."))(Unit{})

law signing_gate:
  for ~digest: Bytes.Bytes -> String
  for -A: Type
  for +r: Policy.Request
  for +mode: Policy.Mode
  for -reject: String -> A
  for -publish: String -> A
  for -send: Unit -> A
  {Policy.authorize(A, r, mode, b => next => next(digest(b)), reject, publish, send) ==
    outcome(A, Policy.valid_input(r), mode, digest(Policy.packed(r)), reject, publish, send) : A}
