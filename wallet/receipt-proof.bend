import Base
import ./gap.bend as G
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B

def conditions(+saved: String, +actual: String, +since: Nat, +birthday: Nat, +limit: Nat, +end: Nat) -> Type:
  {saved == actual : String} & {Nat.is_le(since, birthday) == True{} : Bool} & {Nat.is_le(end, limit) == True{} : Bool}

def accept(+saved: String, +actual: String, +since: Nat, +birthday: Nat, +limit: Nat, +end: Nat, h: conditions(saved, actual, since, birthday, limit, end)) ->
  {G.covers(saved, actual, since, birthday, limit, end) == True{} : Bool}:
  (same, (early, wide)) = h
  %same : {G.covers(saved, _, since, birthday, limit, end) == True{} : Bool}
  %S.eq_refl_sym(saved) : {Bool.and(_, Bool.and(Nat.is_le(since, birthday), Nat.is_le(end, limit))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(since, birthday), True{}, early) : {Bool.and(_, Nat.is_le(end, limit)) == True{} : Bool}
  wide

def evidence(+saved: String, +actual: String, +since: Nat, +birthday: Nat, +limit: Nat, +end: Nat, +ok: {G.covers(saved, actual, since, birthday, limit, end) == True{} : Bool}) ->
  conditions(saved, actual, since, birthday, limit, end):
  +a = String.eq(saved, actual)
  +b = Nat.is_le(since, birthday)
  +c = Nat.is_le(end, limit)
  +bc = B.eq_true_of_and_right(a, Bool.and(b, c), ok)
  (S.eq_of_eq_true(saved, actual, B.eq_true_of_and_left(a, Bool.and(b, c), ok)), (B.eq_true_of_and_left(b, c, bc), B.eq_true_of_and_right(b, c, bc)))

law reuse_exact:
  for +saved: String
  for +actual: String
  for +since: Nat
  for +birthday: Nat
  for +limit: Nat
  for +end: Nat
  ({G.covers(saved, actual, since, birthday, limit, end) == True{} : Bool} -> conditions(saved, actual, since, birthday, limit, end)) &
  (conditions(saved, actual, since, birthday, limit, end) -> {G.covers(saved, actual, since, birthday, limit, end) == True{} : Bool})

def reuse_exact(saved, actual, since, birthday, limit, end):
  (ok => evidence(saved, actual, since, birthday, limit, end, ok), h => accept(saved, actual, since, birthday, limit, end, h))
