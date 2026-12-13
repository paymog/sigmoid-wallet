import Base
import bend-mathlib@0.8.0.0/bool.bend as B
import ./policy.bend as P

type Line is Data:
  Line{value: String, rest: String}

def push(c: Char, l: Line) -> Line:
  Line{s, rest} = l
  Line{SCon{c, s}, rest}

def split(s: String) -> Line:
  match s:
    case SNil{}:
      Line{"", ""}
    case SCon{+c, +rest}:
      Bool.pick(Line, Bool.not(Char.is_eq(c, '\n')), push(c, split(rest)), Line{"", rest})

def split_ok(+s: String, +tail: String, +valid: {P.field(s) == True{} : Bool}) ->
  {split(s ++ ("\n" ++ tail)) == Line{s, tail} : Line}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      +keep = Bool.not(Char.is_eq(c, '\n'))
      +e = B.eq_true_of_and_left(keep, P.field(rest), valid)
      +t = rest ++ ("\n" ++ tail)
      %Equal.sym(Bool, keep, True{}, e) : {Bool.pick(Line, _, push(c, split(t)), Line{"", t}) == Line{SCon{c, rest}, tail} : Line}
      Equal.cong(Line, Line, x => push(c, x), split(t), Line{rest, tail}, split_ok(rest, tail, B.eq_true_of_and_right(keep, P.field(rest), valid)))

def request(scope: String, line: Line) -> P.Request:
  Line{signer, text} = line
  P.Request{scope, signer, text}

def second(line: Line) -> P.Request:
  Line{scope, tail} = line
  request(scope, split(tail))

def first(line: Line) -> P.Request:
  Line{_, body} = line
  second(split(body))

def read(s: String) -> P.Request:
  first(split(s))

def recover(+r: P.Request, +ok: {P.valid(r) == True{} : Bool}) ->
  {read(P.frame(r)) == r : P.Request}:
  match r:
    case P.Request{+scope, +signer, +text}:
      +tail = signer ++ ("\n" ++ text)
      +e = split_ok(scope, tail, B.eq_true_of_and_left(P.field(scope), P.field(signer), ok))
      %Equal.sym(Line, split(scope ++ ("\n" ++ tail)), Line{scope, tail}, e) : {second(_) == P.Request{scope, signer, text} : P.Request}
      Equal.cong(Line, P.Request, l => request(scope, l), split(tail), Line{signer, text}, split_ok(signer, text, B.eq_true_of_and_right(P.field(scope), P.field(signer), ok)))
