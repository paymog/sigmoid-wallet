import Base
import ./identity.bend as I
import bend-mathlib@0.8.0.0/string.bend as Text
import bend-mathlib@0.8.0.0/bool.bend as B

def push(c: Char, pair: String & String) -> String & String:
  (value, rest) = pair
  (SCon{c, value}, rest)

def split(text: String) -> String & String:
  match text:
    case SCon{'+', SCon{c, rest}}:
      push(c, split(rest))
    case SCon{_, rest}:
      ("", rest)
    case SNil{}:
      ("", "")

def unframe(+s: String, +r: String) -> {split(I.field(s, r)) == (s, r) : String & String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +tail}:
      Equal.cong(String & String, String & String, push(c), split(I.field(tail, r)), (tail, r), unframe(tail, r))

def fourth(c: String, n: String, a: String, pair: String & String) -> I.Plan:
  (i, p) = pair
  I.Plan{c, n, a, i, p}

def third(c: String, n: String, pair: String & String) -> I.Plan:
  (a, last) = pair
  fourth(c, n, a, split(last))

def second(c: String, pair: String & String) -> I.Plan:
  (n, suffix) = pair
  third(c, n, split(suffix))

def first(pair: String & String) -> I.Plan:
  (c, rest) = pair
  second(c, split(rest))

def decode(text: String) -> I.Plan:
  first(split(String.drop(text, 10n)))

def zero(+s: String) -> {s == String.drop(s, 0n) : String}:
  match s:
    case SNil{}: {==}
    case SCon{_, _}: {==}

law roundtrip:
  for +plan: I.Plan
  {decode(I.text(plan)) == plan : I.Plan}

def roundtrip(plan):
  match plan:
    case I.Plan{+c, +n, +a, +i, +p}:
      +last = I.field(i, p)
      +suffix = I.field(a, last)
      +rest = I.field(n, suffix)
      %zero(I.field(c, rest)) : {first(split(_)) == I.Plan{c,n,a,i,p} : I.Plan}
      %Equal.sym(String & String, split(I.field(c, rest)), (c, rest), unframe(c, rest)) : {first(_) == I.Plan{c,n,a,i,p} : I.Plan}
      %Equal.sym(String & String, split(I.field(n, suffix)), (n, suffix), unframe(n, suffix)) : {second(c, _) == I.Plan{c,n,a,i,p} : I.Plan}
      %Equal.sym(String & String, split(I.field(a, last)), (a, last), unframe(a, last)) : {third(c, n, _) == I.Plan{c,n,a,i,p} : I.Plan}
      %Equal.sym(String & String, split(I.field(i, p)), (i, p), unframe(i, p)) : {fourth(c, n, a, _) == I.Plan{c,n,a,i,p} : I.Plan}
      {==}

law injective:
  for +a: I.Plan
  for +b: I.Plan
  for h: {I.text(a) == I.text(b) : String}
  {a == b : I.Plan}

def injective(a, b, h):
  %roundtrip(a) : {_ == b : I.Plan}
  %roundtrip(b) : {decode(I.text(a)) == _ : I.Plan}
  Equal.cong(String, I.Plan, decode, I.text(a), I.text(b), h)

law guarded:
  for +version: String
  for +expected: String
  for +saved: String
  for +ok: {I.accepts(version, expected, saved) == True{} : Bool}
  {version == "1" : String} & {expected == saved : String}

def guarded(version, expected, saved, ok):
  a = B.eq_true_of_and_left(String.eq(version, "1"), String.eq(expected, saved), ok)
  b = B.eq_true_of_and_right(String.eq(version, "1"), String.eq(expected, saved), ok)
  (Text.eq_of_eq_true(version, "1", a), Text.eq_of_eq_true(expected, saved, b))

law accepts_current:
  for +saved: String
  {I.accepts("1", saved, saved) == True{} : Bool}

def accepts_current(saved):
  Text.eq_refl(saved)
