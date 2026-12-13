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
