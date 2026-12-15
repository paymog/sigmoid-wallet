import Base
import ./submission.bend as S
import bend-mathlib@0.8.0.0/string.bend as Text
import bend-mathlib@0.8.0.0/bool.bend as B

law exact:
  for +network: String
  for +requested: String
  for +checked: String
  for +supplied: String
  for +ok: {S.authorized(network, requested, checked, supplied) == True{} : Bool}
  {network == requested : String} & {checked == supplied : String}

def exact(network, requested, checked, supplied, ok):
  a = B.eq_true_of_and_left(String.eq(network, requested), String.eq(checked, supplied), ok)
  b = B.eq_true_of_and_right(String.eq(network, requested), String.eq(checked, supplied), ok)
  (Text.eq_of_eq_true(network, requested, a), Text.eq_of_eq_true(checked, supplied, b))

law accepts_checked:
  for +network: String
  for +checked: String
  {S.authorized(network, network, checked, checked) == True{} : Bool}

def accepts_checked(network, checked):
  %Text.eq_refl_sym(network) : {Bool.and(_, String.eq(checked, checked)) == True{} : Bool}
  Text.eq_refl(checked)
