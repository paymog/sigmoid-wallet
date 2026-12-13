import Base

type Mode is Data:
  Review{}
  Sign{code: String}

def permits(mode: Mode, expected: String) -> Bool:
  match mode:
    case Review{}:
      False{}
    case Sign{code}:
      String.eq(code, expected)
