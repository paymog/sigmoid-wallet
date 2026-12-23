import Base
import ./intent.bend as I
import ./review.bend as Review
import ./policy.bend as S
import ../decoding.bend as D
import ../amount.bend as Amount
import ../spend/facts.bend as F

def expected(signer: String, plan: I.Plan) -> Maybe<&2, String>:
  I.Plan{_, _, _, I.Transfer{_, nonce, _, _, _, to, value}} = plan
  Bool.pick(Maybe<&2, String>, List.is_empty(&2, Nat, value) && String.eq(D.hex_text(signer), "0x" ++ D.hex_encode(to)),
    Some{"Sends no funds. If it confirms first, it replaces any other payment with nonce " ++ Amount.decimal(nonce) ++ "."}, None{})

law exact_notice:
  for +signer: String
  for +plan: I.Plan
  {Review.notice(signer, plan) == expected(signer, plan) : Maybe<&2, String>}

def exact_notice(signer, plan):
  match plan:
    case I.Plan{_, _, _, I.Transfer{_, _, _, _, _, _, Nil{}}}: {==}
    case I.Plan{_, _, _, I.Transfer{_, _, _, _, _, _, Con{_, _}}}: {==}

def effect(notice: Maybe<&2, String>, +before: S.Accepted<I.Plan>, after: S.Accepted<I.Plan>) -> Type:
  match notice:
    case None{}: {after == before : S.Accepted<I.Plan>}
    case Some{warning}:
      S.Accepted{plan, scope, lines, raw, F.Facts{net, signer, action, asset, _, fee}} = before
      {after == S.Accepted{plan, scope, warning <> lines, raw, F.Facts{net, signer, action, asset, [], fee}} : S.Accepted<I.Plan>}

def projection(+notice: Maybe<&2, String>, +a: S.Accepted<I.Plan>) -> effect(notice, a, S.project(notice, a)):
  match notice a:
    case None{} _: {==}
    case Some{_} S.Accepted{_, _, _, _, F.Facts{_, _, _, _, _, _}}: {==}

def label(a: S.Accepted<I.Plan>) -> Maybe<&2, String>:
  S.Accepted{p, _, _, _, F.Facts{_, signer, _, _, _, _}} = a
  Review.notice(signer, p)

law exact_review:
  for +a: S.Accepted<I.Plan>
  effect(label(a), a, S.reviewed(a))

def exact_review(a):
  match a:
    case S.Accepted{+p, scope, lines, raw, F.Facts{net, +signer, action, asset, payments, fee}}:
      projection(Review.notice(signer, p), S.Accepted{p, scope, lines, raw, F.Facts{net, signer, action, asset, payments, fee}})
