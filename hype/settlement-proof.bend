import Base
import ./attempt.bend as A
import ./attempt-proof.bend as Posts
import bend-mathlib@0.8.0.0/string.bend as Str
import bend-mathlib@0.8.0.0/bool.bend as B

law exact_evidence:
  for +plan: A.Transfer
  for +row: A.Transfer
  for +h: {A.settled(False{}, plan, Some{row}) == True{} : Bool}
  {plan == row : A.Transfer}

def exact_evidence(plan, row, h):
  match plan row:
    case A.Transfer{+chain, +asset, +sender, +nonce, +dest, +units} A.Transfer{+c, +a, +s, +n, +d, +u}:
      +x = String.eq(chain, c)
      +y = String.eq(asset, a)
      +z = String.eq(sender, s)
      +t = String.eq(nonce, n)
      +r = String.eq(dest, d)
      +v = String.eq(units, u)
      +e = B.eq_true_of_and_left(x && y && z && t && r, v, h)
      +f = B.eq_true_of_and_left(x && y && z && t, r, e)
      +g = B.eq_true_of_and_left(x && y && z, t, f)
      +j = B.eq_true_of_and_left(x && y, z, g)
      %Str.eq_of_eq_true(chain, c, B.eq_true_of_and_left(x, y, j)) : {A.Transfer{chain, asset, sender, nonce, dest, units} == A.Transfer{_, a, s, n, d, u} : A.Transfer}
      %Str.eq_of_eq_true(asset, a, B.eq_true_of_and_right(x, y, j)) : {A.Transfer{chain, asset, sender, nonce, dest, units} == A.Transfer{chain, _, s, n, d, u} : A.Transfer}
      %Str.eq_of_eq_true(sender, s, B.eq_true_of_and_right(x && y, z, g)) : {A.Transfer{chain, asset, sender, nonce, dest, units} == A.Transfer{chain, asset, _, n, d, u} : A.Transfer}
      %Str.eq_of_eq_true(nonce, n, B.eq_true_of_and_right(x && y && z, t, f)) : {A.Transfer{chain, asset, sender, nonce, dest, units} == A.Transfer{chain, asset, sender, _, d, u} : A.Transfer}
      %Str.eq_of_eq_true(dest, d, B.eq_true_of_and_right(x && y && z && t, r, e)) : {A.Transfer{chain, asset, sender, nonce, dest, units} == A.Transfer{chain, asset, sender, nonce, _, u} : A.Transfer}
      %Str.eq_of_eq_true(units, u, B.eq_true_of_and_right(x && y && z && t && r, v, h)) : {A.Transfer{chain, asset, sender, nonce, dest, units} == A.Transfer{chain, asset, sender, nonce, dest, _} : A.Transfer}
      {==}

law settles_match:
  for +plan: A.Transfer
  {A.settled(False{}, plan, Some{plan}) == True{} : Bool}

def settles_match(plan):
  match plan:
    case A.Transfer{+c, +a, +s, +n, +d, +u}:
      %Str.eq_refl_sym(c) : {(_ && String.eq(a, a) && String.eq(s, s) && String.eq(n, n) && String.eq(d, d) && String.eq(u, u)) == True{} : Bool}
      %Str.eq_refl_sym(a) : {(_ && String.eq(s, s) && String.eq(n, n) && String.eq(d, d) && String.eq(u, u)) == True{} : Bool}
      %Str.eq_refl_sym(s) : {(_ && String.eq(n, n) && String.eq(d, d) && String.eq(u, u)) == True{} : Bool}
      %Str.eq_refl_sym(n) : {(_ && String.eq(d, d) && String.eq(u, u)) == True{} : Bool}
      %Str.eq_refl_sym(d) : {(_ && String.eq(u, u)) == True{} : Bool}
      Str.eq_refl(u)

type LedgerPoll is Data:
  LedgerPoll{submit: Bool, evidence: Maybe<&2, A.Transfer>}

def requests(xs: List<&2, LedgerPoll>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      []
    case Con{LedgerPoll{submit, _}, tail}:
      submit <> requests(tail)

def reconcile(xs: List<&2, LedgerPoll>, +plan: A.Transfer, confirmed: Bool) -> Bool:
  match xs:
    case Nil{}:
      confirmed
    case Con{LedgerPoll{_, row}, tail}:
      reconcile(tail, plan, A.settled(confirmed, plan, row))

def any_match(xs: List<&2, LedgerPoll>, +plan: A.Transfer) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{LedgerPoll{_, None{}}, tail}:
      any_match(tail, plan)
    case Con{LedgerPoll{_, Some{row}}, tail}:
      A.matches(plan, row) || any_match(tail, plan)

def sticky(+xs: List<&2, LedgerPoll>, +plan: A.Transfer) -> {reconcile(xs, plan, True{}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{LedgerPoll{_, _}, tail}:
      sticky(tail, plan)

def advance(+found: Bool, +tail: List<&2, LedgerPoll>, +plan: A.Transfer, ih: {reconcile(tail, plan, False{}) == any_match(tail, plan) : Bool}) ->
  {reconcile(tail, plan, found) == Bool.or(found, any_match(tail, plan)) : Bool}:
  match found:
    case True{}:
      sticky(tail, plan)
    case False{}:
      ih

def settled(+xs: List<&2, LedgerPoll>, +plan: A.Transfer) -> {reconcile(xs, plan, False{}) == any_match(xs, plan) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{LedgerPoll{_, None{}}, tail}:
      settled(tail, plan)
    case Con{LedgerPoll{_, Some{row}}, +tail}:
      advance(A.matches(plan, row), tail, plan, settled(tail, plan))

law after_lost_reply:
  for +xs: List<&2, LedgerPoll>
  for +plan: A.Transfer
  {Posts.posts(requests(xs), A.Attempted{}) == 0n : Nat} &
  {reconcile(xs, plan, False{}) == any_match(xs, plan) : Bool}

def after_lost_reply(xs, plan):
  (Posts.spent(requests(xs)), settled(xs, plan))
