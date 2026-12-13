import Base
import bend-mathlib@0.8.0.0/string.bend as MStr
import ./policy.bend as Policy
import ./LAWS.bend as Laws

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
