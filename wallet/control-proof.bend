import Base
import ./control.bend as C
import ../bitcoin/tx.bend as Tx
import bend-mathlib@0.8.0.0/bool.bend as B

def permitted(xs: List<&2, Tx.TxIn>, +frozen: C.Points, +allowed: Maybe<&2, C.Points>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      {C.contains(frozen, C.point(x)) == False{} : Bool} & {C.selected(allowed, C.point(x)) == True{} : Bool} & permitted(rest, frozen, allowed)

law all_inputs:
  for +xs: List<&2, Tx.TxIn>
  for +frozen: C.Points
  for +allowed: Maybe<&2, C.Points>
  for +ok: {C.valid(xs, C.Rules{frozen, allowed}) == True{} : Bool}
  permitted(xs, frozen, allowed)

def clear(+b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({b == False{} : Bool}, B.false_ne_true()(h))

def all_inputs(xs, frozen, allowed, ok):
  match xs:
    case Nil{}:
      Unit{}
    case Con{x, rest}:
      +locked = C.contains(frozen, C.point(x))
      +a = Bool.not(locked)
      +b = C.selected(allowed, C.point(x))
      +c = C.valid(rest, C.Rules{frozen, allowed})
      +bc = B.eq_true_of_and_right(a, Bool.and(b, c), ok)
      (clear(locked, B.eq_true_of_and_left(a, Bool.and(b, c), ok)), (B.eq_true_of_and_left(b, c, bc), all_inputs(rest, frozen, allowed, B.eq_true_of_and_right(b, c, bc))))

law accepts_permitted:
  for +xs: List<&2, Tx.TxIn>
  for +frozen: C.Points
  for +allowed: Maybe<&2, C.Points>
  for h: permitted(xs, frozen, allowed)
  {C.valid(xs, C.Rules{frozen, allowed}) == True{} : Bool}

def accepts_permitted(xs, frozen, allowed, h):
  match xs:
    case Nil{}:
      {==}
    case Con{x, rest}:
      (free, (chosen, tail)) = h
      +b = C.selected(allowed, C.point(x))
      +c = C.valid(rest, C.Rules{frozen, allowed})
      %Equal.sym(Bool, C.contains(frozen, C.point(x)), False{}, free) : {Bool.and(Bool.not(_), Bool.and(b, c)) == True{} : Bool}
      %Equal.sym(Bool, b, True{}, chosen) : {Bool.and(_, c) == True{} : Bool}
      accepts_permitted(rest, frozen, allowed, tail)
