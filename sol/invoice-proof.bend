import Base
import ./shape.bend as H
import ./policy.bend as P
import ../spend/facts.bend as F

def accepts(scope: String, facts: Word(256n) -> F.Facts, review: P.Review, result: P.Decision, invoice: Maybe<&2, H.Fees>) -> Type:
  match invoice:
    case None{}: Unit
    case Some{H.Fees{_, _, cost}}:
      &extra: P.Extra -> {result == Done{P.Accepted{scope, facts(cost), review, extra}} : P.Decision}

def total(+scope: String, -facts: Word(256n) -> F.Facts, +review: P.Review, +tip: Word(256n), +rent: Word(256n), +m: Maybe<&2, Word(256n)>) ->
    accepts(scope, facts, review, P.total(m, scope, facts, review, P.Policy{tip, rent}), Maybe.bind(&2, Word(256n), H.Fees, m, cost => Some{H.Fees{tip, rent, cost}})):
  match m:
    case None{}: Unit{}
    case Some{_}: (P.Policy{tip, rent}, {==})

def charge(+scope: String, -facts: Word(256n) -> F.Facts, +review: P.Review, +rent: Word(256n), +m: Maybe<&2, Word(256n)>) ->
    accepts(scope, facts, review, P.charge(m, H.fee(), rent, scope, facts, review), H.charge(m, rent)):
  match m:
    case None{}: Unit{}
    case Some{+tip}: total(scope, facts, review, tip, rent, H.sum(H.fee(), rent, tip))

def bill(+scope: String, -facts: Word(256n) -> F.Facts, +review: P.Review, +c: H.Creation, +b: H.Budget, +simple: Bool) ->
    accepts(scope, facts, review, P.bill(simple, H.fee(), c, b, scope, facts, review), H.invoice(simple, c, b)):
  match simple:
    case True{}: (P.Plain{}, {==})
    case False{}: charge(scope, facts, review, H.rent(H.creates(c)), H.surcharge(b))

def finish(+scope: String, -facts: Word(256n) -> F.Facts, +review: P.Review, +c: H.Creation, +b: H.Budget, +fees: H.Fees,
    paid: {H.fees(c, b) == Some{fees} : Maybe<&2, H.Fees>}) ->
    accepts(scope, facts, review, P.finish(c, b, scope, facts, review), Some{fees}):
  %paid : accepts(scope, facts, review, P.finish(c, b, scope, facts, review), _)
  bill(scope, facts, review, c, b, H.basic(c, b))

