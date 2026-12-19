import Base
import ./rules.bend as R
import ./facts.bend as F

type Reason is Data:
  WrongNetwork{}
  WrongSigner{}
  UnknownAsset{}
  ActionNotAllowed{}
  RecipientNotAllowed{position: Nat}
  NoPayment{}

def require(ok: Bool, why: Reason, rest: List<&2, Reason>) -> List<&2, Reason>:
  match ok:
    case True{}:
      rest
    case False{}:
      why <> rest

def recipients(xs: List<&2, F.Payment>, +rs: R.Recipients, +position: Nat) -> List<&2, Reason>:
  match xs:
    case Nil{}:
      []
    case F.Payment{id, _} <> rest:
      require(R.permits(rs, id), RecipientNotAllowed{position}, recipients(rest, rs, 1n+position))

def same_action(a: R.Action, b: R.Action) -> Bool:
  match a b:
    case R.Transfer{} R.Transfer{}:
      True{}

def asset(found: Maybe<&2, R.Asset>, action: R.Action, xs: List<&2, F.Payment>) -> List<&2, Reason>:
  match found:
    case None{}:
      [UnknownAsset{}]
    case Some{R.Asset{_, expected, rs, _, _, _}}:
      require(same_action(action, expected), ActionNotAllowed{}, recipients(xs, rs, 1n))

def check(+rules: R.Rules, facts: F.Facts) -> List<&2, Reason>:
  F.Facts{net, id, action, name, +xs, _} = facts
  require(String.eq(net, R.network(rules)), WrongNetwork{},
    require(String.eq(id, R.signer(rules)), WrongSigner{},
      require(Bool.not(List.is_empty(&2, F.Payment, xs)), NoPayment{},
        asset(R.find(rules, name), action, xs))))

def allowed(rules: R.Rules, facts: F.Facts) -> Bool:
  List.is_empty(&2, Reason, check(rules, facts))
