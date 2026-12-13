import Base
import ./policy.bend as Policy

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
