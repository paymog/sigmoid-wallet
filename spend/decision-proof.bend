import Base
import ./decision.bend as G
import ./facts.bend as F
import ./rules.bend as R
import ./allow.bend as A
import ./ceiling.bend as C
import ./second.bend as D
import ./ledger.bend as L

def empty(errors: G.Reasons) -> Bool:
  List.is_empty(&2, String, errors)

def amounts(sum: Maybe<&2, Word(256n)>, +r: R.Rules, +id: String, fee: Word(256n), own: String, ctx: G.Context) -> Bool:
  match sum:
    case None{}:
      False{}
    case Some{+w}:
      G.Context{+now, quotes, code, found, ok} = ctx
      Bool.and(C.allowed(r, id, w, fee, now, quotes), empty(D.decide(r, id, w, code, now, own, found, ok)))

def permitted(e: Maybe<&2, G.Evidence>, +r: R.Rules, ctx: G.Context) -> Bool:
  match e:
    case None{}:
      False{}
    case Some{G.Evidence{+f, own, _}}:
      F.Facts{_, _, _, id, xs, fee} = f
      Bool.and(A.allowed(r, f), amounts(F.total(xs), r, id, fee, own, ctx))

def ceilings(+xs: C.Errors, +rest: G.Reasons) ->
  {empty(G.reasons(xs, rest)) == Bool.and(List.is_empty(&2, C.Reason, xs), empty(rest)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def allow(+xs: List<&2, A.Reason>, +rest: G.Reasons, +other: Bool, +eq: {empty(rest) == other : Bool}) ->
  {empty(G.messages(xs, rest)) == Bool.and(List.is_empty(&2, A.Reason, xs), other) : Bool}:
  match xs:
    case Nil{}:
      eq
    case _ <> _:
      {==}

def charge(+sum: Maybe<&2, Word(256n)>, +xs: List<&2, A.Reason>, +r: R.Rules, +id: String, +fee: Word(256n), +own: String, +ctx: G.Context) ->
  {empty(G.charge(G.Reasons, sum, xs, r, id, fee, own, errors => errors, _ => _ => _ => f => f(ctx))) == Bool.and(List.is_empty(&2, A.Reason, xs), amounts(sum, r, id, fee, own, ctx)) : Bool}:
  match sum ctx:
    case None{} _:
      allow(xs, ["payment total overflow"], False{}, {==})
    case Some{+w} G.Context{+now, +quotes, +code, +found, +ok}:
      +c : G.Context = G.Context{now, quotes, code, found, ok}
      allow(xs, G.limits(r, id, w, fee, own, c), amounts(Some{w}, r, id, fee, own, c),
        ceilings(C.check(r, id, w, fee, now, quotes), D.decide(r, id, w, code, now, own, found, ok)))

law checks_exactly:
  for +e: Maybe<&2, G.Evidence>
  for +r: R.Rules
  for +ctx: G.Context
  {empty(G.check(G.Reasons, e, r, errors => errors, _ => _ => _ => f => f(ctx))) == permitted(e, r, ctx) : Bool}

def checks_exactly(e, r, ctx):
  match e:
    case None{}:
      {==}
    case Some{G.Evidence{F.Facts{net, signer, action, +id, +xs, +fee}, +own, _}}:
      charge(F.total(xs), A.check(r, F.Facts{net, signer, action, id, xs, fee}), r, id, fee, own, ctx)

def accepted(o: L.Outcome) -> Bool:
  match o:
    case L.Refuse{_}:
      False{}
    case L.Append{}:
      True{}
    case L.Duplicate{}:
      True{}

law reserved_exactly:
  for +out: L.Outcome
  for +errors: G.Reasons
  {empty(G.finish(out, errors)) == Bool.and(empty(errors), accepted(out)) : Bool}

def reserved_exactly(out, errors):
  match out errors:
    case L.Refuse{_} Nil{}:
      {==}
    case L.Refuse{_} _ <> _:
      {==}
    case L.Append{} Nil{}:
      {==}
    case L.Append{} _ <> _:
      {==}
    case L.Duplicate{} Nil{}:
      {==}
    case L.Duplicate{} _ <> _:
      {==}
