import Base

def swap(+c: Char) -> Char:
  Bool.pick(Char, Char.is_eq(c, ':'), '-', Bool.pick(Char, Char.is_eq(c, '-'), ':', c))

def encode(s: String) -> String:
  match s:
    case SNil{}:
      ""
    case SCon{c, rest}:
      SCon{swap(c), encode(rest)}
