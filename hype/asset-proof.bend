import Base
import ./asset.bend as A
import ./intent.bend as I
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

law only_reviewable_assets:
  for +network: Bool
  for +token: String
  for +decimals: Nat
  for +h: {A.accepts(network, token, decimals) == True{} : Bool}
  {I.token(network) == token : String} & {decimals == 8n : Nat}

def only_reviewable_assets(network, token, decimals, h):
  +a = String.eq(I.token(network), token)
  +b = Nat.is_eq(decimals, 8n)
  (S.eq_of_eq_true(I.token(network), token, B.eq_true_of_and_left(a, b, h)), N.eq_of_is_eq(decimals, 8n, B.eq_true_of_and_right(a, b, h)))

law accepts_matches:
  for +network: Bool
  for +token: String
  for +decimals: Nat
  for id: {I.token(network) == token : String}
  for scale: {decimals == 8n : Nat}
  {A.accepts(network, token, decimals) == True{} : Bool}

def accepts_matches(network, token, decimals, id, scale):
  %id : {A.accepts(network, _, decimals) == True{} : Bool}
  %Equal.sym(Nat, decimals, 8n, scale) : {A.accepts(network, I.token(network), _) == True{} : Bool}
  %S.eq_refl_sym(I.token(network)) : {Bool.and(_, Nat.is_eq(8n, 8n)) == True{} : Bool}
  {==}
