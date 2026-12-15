import Base
import ./asset.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as S

law owner_and_mint:
  for +mint: String
  for +owner: String
  for +scale: String
  for +m: String
  for +o: String
  for +s: String
  for +ok: {A.accepts(mint, owner, scale, m, o, s) == True{} : Bool}
  {mint == m : String} & {owner == o : String} & {scale == s : String}

def owner_and_mint(mint, owner, scale, m, o, s, ok):
  +a = String.eq(mint, m)
  +b = String.eq(owner, o)
  +c = String.eq(scale, s)
  +tail = B.eq_true_of_and_right(a, Bool.and(b, c), ok)
  (S.eq_of_eq_true(mint, m, B.eq_true_of_and_left(a, Bool.and(b, c), ok)), (S.eq_of_eq_true(owner, o, B.eq_true_of_and_left(b, c, tail)), S.eq_of_eq_true(scale, s, B.eq_true_of_and_right(b, c, tail))))

law matching_account:
  for +mint: String
  for +owner: String
  for +scale: String
  {A.accepts(mint, owner, scale, mint, owner, scale) == True{} : Bool}

def matching_account(mint, owner, scale):
  %S.eq_refl_sym(mint) : {Bool.and(_, Bool.and(String.eq(owner, owner), String.eq(scale, scale))) == True{} : Bool}
  %S.eq_refl_sym(owner) : {Bool.and(_, String.eq(scale, scale)) == True{} : Bool}
  S.eq_refl(scale)
