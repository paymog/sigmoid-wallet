import Base
import ./asset.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as S

law isolated:
  for +a: A.Asset
  for +b: A.Asset
  for +h: {A.same(a, b) == True{} : Bool}
  {a == b : A.Asset}

def isolated(a, b, h):
  A.Contract{d, g, c} = a
  A.Contract{e, j, k} = b
  +x = String.eq(d, e)
  +y = String.eq(g, j)
  +z = String.eq(c, k)
  +tail = B.eq_true_of_and_right(x, Bool.and(y, z), h)
  %S.eq_of_eq_true(d, e, B.eq_true_of_and_left(x, Bool.and(y, z), h)) : {A.Contract{d,g,c} == A.Contract{_,j,k} : A.Asset}
  %S.eq_of_eq_true(g, j, B.eq_true_of_and_left(y, z, tail)) : {A.Contract{d,g,c} == A.Contract{d,_,k} : A.Asset}
  %S.eq_of_eq_true(c, k, B.eq_true_of_and_right(y, z, tail)) : {A.Contract{d,g,c} == A.Contract{d,g,_} : A.Asset}
  {==}

law recognized:
  for +a: A.Asset
  {A.same(a, a) == True{} : Bool}

def recognized(a):
  A.Contract{d, g, c} = a
  %S.eq_refl_sym(d) : {Bool.and(_, Bool.and(String.eq(g, g), String.eq(c, c))) == True{} : Bool}
  %S.eq_refl_sym(g) : {Bool.and(_, String.eq(c, c)) == True{} : Bool}
  S.eq_refl(c)
