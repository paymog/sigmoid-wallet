import Base
import ./rules.bend as R
import ./facts.bend as F
import ./allow.bend as A

def Payments() -> Data:
  List<&2, F.Payment>

def every(xs: Payments, +rs: R.Recipients) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case F.Payment{id, _} <> rest:
      Bool.and(R.permits(rs, id), every(rest, rs))

def action_eq(a: R.Action, b: R.Action) -> Bool:
  match a b:
    case R.Transfer{} R.Transfer{}:
      True{}

def matches(found: Maybe<&2, R.Asset>, action: R.Action, xs: Payments) -> Bool:
  match found:
    case None{}:
      False{}
    case Some{R.Asset{_, expected, rs, _, _, _}}:
      Bool.and(action_eq(action, expected), every(xs, rs))

def specification(+r: R.Rules, f: F.Facts) -> Bool:
  F.Facts{net, id, action, name, +xs, _} = f
  Bool.and(String.eq(net, R.network(r)),
    Bool.and(String.eq(id, R.signer(r)),
      Bool.and(Bool.not(List.is_empty(&2, F.Payment, xs)),
        matches(R.find(r, name), action, xs))))

def empty(xs: List<&2, A.Reason>) -> Bool:
  List.is_empty(&2, A.Reason, xs)

def step(ok: Bool, why: A.Reason, +rest: List<&2, A.Reason>, +spec: Bool, +ih: {empty(rest) == spec : Bool}) ->
  {empty(A.require(ok, why, rest)) == Bool.and(ok, spec) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      ih

def payments(+xs: Payments, +rs: R.Recipients, +i: Nat) ->
  {empty(A.recipients(xs, rs, i)) == every(xs, rs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case F.Payment{+id, _} <> +rest:
      step(R.permits(rs, id), A.RecipientNotAllowed{i}, A.recipients(rest, rs, 1n+i), every(rest, rs), payments(rest, rs, 1n+i))

def asset(+found: Maybe<&2, R.Asset>, +action: R.Action, +xs: Payments) ->
  {empty(A.asset(found, action, xs)) == matches(found, action, xs) : Bool}:
  match found:
    case None{}:
      {==}
    case Some{R.Asset{_, R.Transfer{}, +rs, _, _, _}}:
      match action:
        case R.Transfer{}:
          payments(xs, rs, 1n)

law allowed_exactly:
  for +r: R.Rules
  for +f: F.Facts
  {A.allowed(r, f) == specification(r, f) : Bool}

def allowed_exactly(r, f):
  match f:
    case F.Facts{+net, +id, +action, +name, +xs, _}:
      +found = R.find(r, name)
      +full = Bool.not(List.is_empty(&2, F.Payment, xs))
      +who = String.eq(id, R.signer(r))
      +errors = A.asset(found, action, xs)
      +ok = matches(found, action, xs)
      +p = step(full, A.NoPayment{}, errors, ok, asset(found, action, xs))
      +rest = A.require(full, A.NoPayment{}, errors)
      +q = step(who, A.WrongSigner{}, rest, Bool.and(full, ok), p)
      step(String.eq(net, R.network(r)), A.WrongNetwork{}, A.require(who, A.WrongSigner{}, rest), Bool.and(who, Bool.and(full, ok)), q)

law no_reasons_exactly:
  for +r: R.Rules
  for +f: F.Facts
  {List.is_empty(&2, A.Reason, A.check(r, f)) == A.allowed(r, f) : Bool}

def no_reasons_exactly(r, f):
  {==}

def deny(a: Bool, +b: Bool, +no: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      no
    case False{}:
      {==}

def mixed(+before: Payments, +id: String, +w: Word(256n), +after: Payments, +rs: R.Recipients, +bad: {R.permits(rs, id) == False{} : Bool}) ->
  {every(List.append(&2, F.Payment, before, F.Payment{id, w} <> after), rs) == False{} : Bool}:
  match before:
    case Nil{}:
      %Equal.sym(Bool, R.permits(rs, id), False{}, bad) : {Bool.and(_, every(after, rs)) == False{} : Bool}
      {==}
    case F.Payment{+other, _} <> +rest:
      deny(R.permits(rs, other), every(List.append(&2, F.Payment, rest, F.Payment{id, w} <> after), rs), mixed(rest, id, w, after, rs, bad))

law mixed_refused:
  for +r: R.Rules
  for +net: String
  for +signer: String
  for +action: R.Action
  for +name: String
  for +before: Payments
  for +id: String
  for +w: Word(256n)
  for +after: Payments
  for +fee: Word(256n)
  for +asset_id: String
  for +expected: R.Action
  for +rs: R.Recipients
  for +payment: R.Units
  for +daily: R.Units
  for +second: String
  for +found: {R.find(r, name) == Some{R.Asset{asset_id, expected, rs, payment, daily, second}} : Maybe<&2, R.Asset>}
  for +bad: {R.permits(rs, id) == False{} : Bool}
  {A.allowed(r, F.Facts{net, signer, action, name, List.append(&2, F.Payment, before, F.Payment{id, w} <> after), fee}) == False{} : Bool}

def mixed_refused(r, net, signer, action, name, before, id, w, after, fee, asset_id, expected, rs, payment, daily, second, found, bad):
  +xs = List.append(&2, F.Payment, before, F.Payment{id, w} <> after)
  +f : F.Facts = F.Facts{net, signer, action, name, xs, fee}
  +a : R.Asset = R.Asset{asset_id, expected, rs, payment, daily, second}
  +m = matches(R.find(r, name), action, xs)
  +full = Bool.not(List.is_empty(&2, F.Payment, xs))
  +who = String.eq(signer, R.signer(r))
  +no = Equal.trans(Bool, m, matches(Some{a}, action, xs), False{},
    Equal.cong(Maybe<&2, R.Asset>, Bool, x => matches(x, action, xs), R.find(r, name), Some{a}, found),
    deny(action_eq(action, expected), every(xs, rs), mixed(before, id, w, after, rs, bad)))
  Equal.trans(Bool, A.allowed(r, f), specification(r, f), False{}, allowed_exactly(r, f),
    deny(String.eq(net, R.network(r)), Bool.and(who, Bool.and(full, m)), deny(who, Bool.and(full, m), deny(full, m, no))))
