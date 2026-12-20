import Base
import ./rules.bend as R
import ./rules-proof.bend as RP
import ./decimal-proof.bend as Decimal
import bend-mathlib@0.8.0.0/bool.bend as B
import ./ledger.bend as D
import ./facts.bend as F
import ./quote.bend as Q
import ./sum-proof.bend as W
import ./independent-proof.bend as P
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/string.bend as S


def appended(result: D.Outcome) -> Bool:
  match result:
    case D.Append{}:
      True{}
    case D.Duplicate{}:
      False{}
    case D.Refuse{_}:
      False{}

def compare(+ok: Bool) -> {appended(D.compare(ok)) == ok : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def overflow(+n: Nat, +p: Nat, +cap: Word(n), +h: Decimal.exact(n, None{}, p)) ->
  {False{} == Nat.is_le(p, Word.to_nat(n, cap)) : Bool}:
  Equal.sym(Bool, Nat.is_le(p, Word.to_nat(n, cap)), False{}, N.not_le_of_lt(Word.to_nat(n, cap), p,
    N.lt_of_lt_of_le(Word.to_nat(n, cap), L.pow2(n), p, L.word_to_nat_lt(n, cap), h)))

def check(+m: Maybe<&2, Word(256n)>, +p: Nat, +cap: Word(256n), +h: Decimal.exact(256n, m, p)) ->
  {appended(D.check(m, cap)) == Nat.is_le(p, W.value(cap)) : Bool}:
  match m:
    case None{}:
      overflow(256n, p, cap, h)
    case Some{+w}:
      %h : {appended(D.check(Some{w}, cap)) == Nat.is_le(_, W.value(cap)) : Bool}
      %L.word_cmp_nat(256n, w, cap) : {appended(D.check(Some{w}, cap)) == Cmp.is_le(_) : Bool}
      compare(Cmp.is_le(Word.cmp(256n, w, cap)))

def both(+out: D.Outcome, +other: D.Outcome) ->
  {appended(D.both(out, _ => other)) == Bool.and(appended(out), appended(other)) : Bool}:
  match out:
    case D.Append{}:
      {==}
    case D.Duplicate{}:
      {==}
    case D.Refuse{_}:
      {==}

def fits(~daily: String -> Word(256n), +next: D.Entries, +t: Nat, +id: String) -> Bool:
  Nat.is_le(P.total(next, id, t), W.value(daily(id)))

def budget(~daily: String -> Word(256n), +next: D.Entries, +t: Nat, +id: String) ->
  {appended(D.check(D.used(next, id, t), daily(id))) == fits(~daily, next, t, id) : Bool}:
  check(D.used(next, id, t), P.total(next, id, t), daily(id), P.used(next, id, t))

def twice(+b: Bool) -> {b == Bool.and(b, b) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def budgets(~daily: String -> Word(256n), +same: Bool, +next: D.Entries, +t: Nat, +id: String, +dest: String,
  +eq: {String.eq(id, dest) == same : Bool}) ->
  {appended(D.budgets(same, next, t, id, dest, daily(id), daily(dest))) == Bool.and(fits(~daily, next, t, id), fits(~daily, next, t, dest)) : Bool}:
  match same:
    case True{}:
      +b = fits(~daily, next, t, id)
      %S.eq_of_eq_true(id, dest, eq) : {appended(D.check(D.used(next, id, t), daily(id))) == Bool.and(b, fits(~daily, next, t, _)) : Bool}
      Equal.trans(Bool, appended(D.check(D.used(next, id, t), daily(id))), b, Bool.and(b, b), budget(~daily, next, t, id), twice(b))
    case False{}:
      +a = D.check(D.used(next, id, t), daily(id))
      +b = D.check(D.used(next, dest, t), daily(dest))
      %budget(~daily, next, t, id) : {appended(D.both(a, _ => b)) == Bool.and(_, fits(~daily, next, t, dest)) : Bool}
      %budget(~daily, next, t, dest) : {appended(D.both(a, _ => b)) == Bool.and(appended(a), _) : Bool}
      both(a, b)

def attempt(~daily: String -> Word(256n), +xs: D.Entries, e: D.Entry) -> D.Outcome:
  D.Entry{t, +name, w, +fee, code, +ps} = e
  D.reserve(xs, daily(name), daily(D.target(name, fee)), D.Entry{t, name, w, fee, code, ps})

law fresh_exactly:
  for ~daily: String -> Word(256n)
  for +xs: D.Entries
  for +t: Nat
  for +id: String
  for +w: Word(256n)
  for +fee: Word(256n)
  for +code: String
  for +ps: D.Points
  for +time: N.le(D.last(xs), t)
  for +fresh: {D.lookup(xs, id, w, fee, code) == D.Fresh{} : D.Identity}
  {appended(attempt(~daily, xs, D.Entry{t, id, w, fee, code, ps})) == Bool.and(
    fits(~daily, D.Entry{t, id, w, fee, code, ps} <> xs, t, id), fits(~daily, D.Entry{t, id, w, fee, code, ps} <> xs, t, D.target(id, fee))) : Bool}

def fresh_exactly(daily, xs, t, id, w, fee, code, ps, time, fresh):
  +dest = D.target(id, fee)
  +next : D.Entries = D.Entry{t, id, w, fee, code, ps} <> xs
  +out = D.budgets(String.eq(id, dest), next, t, id, dest, daily(id), daily(dest))
  +ok = Bool.and(fits(~daily, next, t, id), fits(~daily, next, t, dest))
  %Equal.sym(Bool, Nat.is_le(D.last(xs), t), True{}, time) :
    {appended(D.decide(_, D.lookup(xs, id, w, fee, code), _ => out)) == ok : Bool}
  %Equal.sym(D.Identity, D.lookup(xs, id, w, fee, code), D.Fresh{}, fresh) :
    {appended(D.decide(True{}, _, _ => out)) == ok : Bool}
  budgets(~daily, String.eq(id, dest), next, t, id, dest, {==})

def shrink(same: Bool, before: Bool, after: Bool, +w: Word(256n), +x: Nat, +y: Nat, +h: N.le(y, x),
  implies: {after == True{} : Bool} -> {before == True{} : Bool}) ->
  N.le(P.contribution(Bool.and(same, after), w, y), P.contribution(Bool.and(same, before), w, x)):
  match same before after:
    case False{} _ _:
      h
    case True{} False{} False{}:
      h
    case True{} False{} True{}:
      %Equal.sym(Bool, False{}, True{}, implies({==})) : N.le(Nat.add(W.value(w), y), P.contribution(_, w, x))
      N.add_le_add_left(y, x, W.value(w), h)
    case True{} True{} False{}:
      N.le_trans(y, x, Nat.add(W.value(w), x), h, N.le_add_left(x, W.value(w)))
    case True{} True{} True{}:
      N.add_le_add_left(y, x, W.value(w), h)

def pick_le(+b: Bool, +x: Nat, +y: Nat, +p: Nat, +q: Nat, +a: N.le(y, x), +h: N.le(q, p)) -> N.le(P.pick(b, y, q), P.pick(b, x, p)):
  match b:
    case False{}: h
    case True{}: N.add_le_add(y, q, x, p, a, h)

def decay(+xs: D.Entries, +bs: P.Mask, +id: String, +t: Nat, +now: Nat, +later: N.le(t, now)) ->
  N.le(P.selected(xs, bs, id, now), P.selected(xs, bs, id, t)):
  match xs:
    case Nil{}: N.le_refl(0n)
    case D.Entry{+s, +name, +w, +fee, _, _} <> +rest:
      +same = String.eq(name, id)
      +a = D.active(s, t)
      +b = D.active(s, now)
      +h = shrink(same, a, b, w, 0n, 0n, N.le_refl(0n), z => N.lt_of_le_of_lt(t, now, Nat.add(s, 86400n), later, z))
      +cost = String.eq(D.target(name, fee), id)
      +x = P.contribution(Bool.and(same, a), w, 0n)
      +y = P.contribution(Bool.and(same, b), w, 0n)
      pick_le(P.take(bs), P.contribution(Bool.and(cost, a), fee, x), P.contribution(Bool.and(cost, b), fee, y),
        P.selected(rest, P.drop(bs), id, t), P.selected(rest, P.drop(bs), id, now),
        shrink(cost, a, b, fee, x, y, h, z => N.lt_of_le_of_lt(t, now, Nat.add(s, 86400n), later, z)),
        decay(rest, P.drop(bs), id, t, now, later))

def impossible_true(+b: Bool, +h: {False{} == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def permits(+ok: Bool, +key: D.Identity, +out: D.Outcome, +yes: {appended(D.decide(ok, key, _ => out)) == True{} : Bool}) ->
  {ok == True{} : Bool} & {appended(out) == True{} : Bool}:
  match ok key:
    case False{} _:
      (yes, impossible_true(appended(out), yes))
    case True{} D.Same{}:
      ({==}, impossible_true(appended(out), yes))
    case True{} D.Conflict{}:
      ({==}, impossible_true(appended(out), yes))
    case True{} D.Fresh{}:
      ({==}, yes)

def at_last(~daily: String -> Word(256n), +xs: D.Entries, +id: String) -> Type:
  @+bs:P.Mask -> P.yes(P.independent(xs, bs)) -> N.le(P.selected(xs, bs, id, D.last(xs)), W.value(daily(id)))

def later(~daily: String -> Word(256n), +xs: D.Entries, +id: String, +t: Nat, +time: N.le(D.last(xs), t),
  h: at_last(~daily, xs, id), +bs: P.Mask, +ok: P.yes(P.independent(xs, bs))) -> N.le(P.selected(xs, bs, id, t), W.value(daily(id))):
  N.le_trans(P.selected(xs, bs, id, t), P.selected(xs, bs, id, D.last(xs)), W.value(daily(id)), decay(xs, bs, id, D.last(xs), t, time), h(bs)(ok))

def safe(~daily: String -> Word(256n), +xs: D.Entries, +id: String, +fit: P.yes(fits(~daily, xs, D.last(xs), id))) -> at_last(~daily, xs, id):
  +bs => +ok => N.le_trans(P.selected(xs, bs, id, D.last(xs)), P.total(xs, id, D.last(xs)), W.value(daily(id)),
    P.sound(xs, bs, id, D.last(xs), ok), fit)

def unrelated(+b: Bool, +x: Nat, +cap: Nat, +ok: N.le(x, cap)) -> N.le(P.pick(b, 0n, x), cap):
  match b:
    case False{}: ok
    case True{}: ok

def inserted(~daily: String -> Word(256n), +pay: Bool, +cost: Bool, +xs: D.Entries, +id: String, +t: Nat, +name: String,
  +w: Word(256n), +fee: Word(256n), +code: String, +ps: D.Points, +a: {String.eq(name, id) == pay : Bool}, +b: {String.eq(D.target(name, fee), id) == cost : Bool},
  old: at_last(~daily, xs, id), +time: N.le(D.last(xs), t),
  +ok: {Bool.and(fits(~daily, D.Entry{t, name, w, fee, code, ps} <> xs, t, name), fits(~daily, D.Entry{t, name, w, fee, code, ps} <> xs, t, D.target(name, fee))) == True{} : Bool}) ->
  at_last(~daily, D.Entry{t, name, w, fee, code, ps} <> xs, id):
  match pay cost:
    case True{} _:
      +next : D.Entries = D.Entry{t, name, w, fee, code, ps} <> xs
      %S.eq_of_eq_true(name, id, a) : at_last(~daily, next, _)
      safe(~daily, next, name, P.left(fits(~daily, next, t, name), fits(~daily, next, t, D.target(name, fee)), ok))
    case False{} True{}:
      +next : D.Entries = D.Entry{t, name, w, fee, code, ps} <> xs
      %S.eq_of_eq_true(D.target(name, fee), id, b) : at_last(~daily, next, _)
      safe(~daily, next, D.target(name, fee), P.right(fits(~daily, next, t, name), fits(~daily, next, t, D.target(name, fee)), ok))
    case False{} False{}:
      +bs => +free =>
        +tail = P.drop(bs)
        +e : D.Entry = D.Entry{t, name, w, fee, code, ps}
        +yes = P.right(Bool.not(P.take(bs)) || P.clear(xs, tail, e), P.independent(xs, tail), free)
        +x = P.selected(xs, tail, id, t)
        +active = D.active(t, t)
        %Equal.sym(Bool, String.eq(D.target(name, fee), id), False{}, b) :
          N.le(P.pick(P.take(bs), P.contribution(Bool.and(_, active), fee, P.contribution(Bool.and(String.eq(name, id), active), w, 0n)), x), W.value(daily(id)))
        %Equal.sym(Bool, String.eq(name, id), False{}, a) : N.le(P.pick(P.take(bs), P.contribution(Bool.and(_, active), w, 0n), x), W.value(daily(id)))
        unrelated(P.take(bs), x, W.value(daily(id)), later(~daily, xs, id, t, time, old, tail, yes))

def permitted(~daily: String -> Word(256n), +xs: D.Entries, +id: String, +t: Nat, +name: String, +w: Word(256n), +fee: Word(256n), +code: String, +ps: D.Points,
  h: at_last(~daily, xs, id), proof: N.le(D.last(xs), t) & {appended(D.budgets(String.eq(name, D.target(name, fee)),
    D.Entry{t, name, w, fee, code, ps} <> xs, t, name, D.target(name, fee), daily(name), daily(D.target(name, fee)))) == True{} : Bool}) ->
  at_last(~daily, D.Entry{t, name, w, fee, code, ps} <> xs, id):
  (time, fit) = proof
  +next : D.Entries = D.Entry{t, name, w, fee, code, ps} <> xs
  +dest = D.target(name, fee)
  +same = String.eq(name, dest)
  +checked = D.budgets(same, next, t, name, dest, daily(name), daily(dest))
  +ok = Bool.and(fits(~daily, next, t, name), fits(~daily, next, t, dest))
  +both_fit = Equal.trans(Bool, ok, appended(checked), True{}, Equal.sym(Bool, appended(checked), ok, budgets(~daily, same, next, t, name, dest, {==})), fit)
  inserted(~daily, String.eq(name, id), String.eq(dest, id), xs, id, t, name, w, fee, code, ps, {==}, {==}, h, time, both_fit)

def step(~daily: String -> Word(256n), +out: D.Outcome, +xs: D.Entries, +id: String, +t: Nat, +name: String, +w: Word(256n), +fee: Word(256n), +code: String, +ps: D.Points,
  h: at_last(~daily, xs, id), +eq: {attempt(~daily, xs, D.Entry{t, name, w, fee, code, ps}) == out : D.Outcome}) ->
  at_last(~daily, D.apply(out, xs, D.Entry{t, name, w, fee, code, ps}), id):
  match out:
    case D.Duplicate{}:
      h
    case D.Refuse{_}:
      h
    case D.Append{}:
      +e : D.Entry = D.Entry{t, name, w, fee, code, ps}
      +next : D.Entries = e <> xs
      +dest = D.target(name, fee)
      +same = String.eq(name, dest)
      +checked = D.budgets(same, next, t, name, dest, daily(name), daily(dest))
      +yes = Equal.cong(D.Outcome, Bool, appended, attempt(~daily, xs, e), D.Append{}, eq)
      permitted(~daily, xs, id, t, name, w, fee, code, ps, h,
        permits(Nat.is_le(D.last(xs), t), D.lookup(xs, name, w, fee, code), checked, yes))

def trace(~daily: String -> Word(256n), attempts: D.Entries, +xs: D.Entries) -> D.Entries:
  match attempts:
    case Nil{}:
      xs
    case +e <> rest:
      trace(~daily, rest, D.apply(attempt(~daily, xs, e), xs, e))

def invariant(~daily: String -> Word(256n), +attempts: D.Entries, +xs: D.Entries, +id: String, h: at_last(~daily, xs, id)) ->
  at_last(~daily, trace(~daily, attempts, xs), id):
  match attempts:
    case Nil{}:
      h
    case D.Entry{+t, +name, +w, +fee, +code, +ps} <> +rest:
      +e : D.Entry = D.Entry{t, name, w, fee, code, ps}
      +out = attempt(~daily, xs, e)
      invariant(~daily, rest, D.apply(out, xs, e), id, step(~daily, out, xs, id, t, name, w, fee, code, ps, h, {==}))

law independent_cap:
  for ~daily: String -> Word(256n)
  for +attempts: D.Entries
  for +xs: D.Entries
  for +id: String
  for +now: Nat
  for +bs: P.Mask
  for +initial: P.yes(fits(~daily, xs, D.last(xs), id))
  for +time: N.le(D.last(trace(~daily, attempts, xs)), now)
  for +free: P.yes(P.independent(trace(~daily, attempts, xs), bs))
  N.le(P.selected(trace(~daily, attempts, xs), bs, id, now), W.value(daily(id)))

def independent_cap(daily, attempts, xs, id, now, bs, initial, time, free):
  later(~daily, trace(~daily, attempts, xs), id, now, time,
    invariant(~daily, attempts, xs, id, safe(~daily, xs, id, initial)), bs, free)

law effect:
  for +result: D.Outcome
  for +xs: D.Entries
  for +e: D.Entry
  {D.apply(result, xs, e) == Bool.pick(D.Entries, appended(result), e <> xs, xs) : D.Entries}

def effect(result, xs, e):
  match result:
    case D.Append{}:
      {==}
    case D.Duplicate{}:
      {==}
    case D.Refuse{_}:
      {==}

def join(added: D.Entries, xs: D.Entries) -> D.Entries:
  List.append(&2, D.Entry, added, xs)

def absent(xs: D.Entries, +code: String) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case D.Entry{_, _, _, _, key, _} <> rest:
      Bool.and(Bool.not(String.eq(key, code)), absent(rest, code))

def skip(+same: Bool, +match_id: D.Identity, +rest: D.Identity, +no: {Bool.not(same) == True{} : Bool}) ->
  {Bool.pick(Unit -> D.Identity, same, _ => match_id, _ => rest)(Unit{}) == rest : D.Identity}:
  match same:
    case False{}:
      {==}
    case True{}:
      %no : {Bool.pick(Unit -> D.Identity, _, _ => match_id, _ => rest)(Unit{}) == rest : D.Identity}
      {==}

law identity:
  for +before: D.Entries
  for +after: D.Entries
  for +t: Nat
  for +name: String
  for +amount: Word(256n)
  for +cost: Word(256n)
  for +id: String
  for +w: Word(256n)
  for +fee: Word(256n)
  for +code: String
  for +ps: D.Points
  for +first: {absent(before, code) == True{} : Bool}
  {D.lookup(join(before, D.Entry{t, name, amount, cost, code, ps} <> after), id, w, fee, code) ==
    Bool.pick(D.Identity, String.eq(name, id) && Nat.is_eq(W.value(amount), W.value(w)) && Nat.is_eq(W.value(cost), W.value(fee)), D.Same{}, D.Conflict{}) : D.Identity}

def identity(before, after, t, name, amount, cost, id, w, fee, code, ps, first):
  match before:
    case Nil{}:
      +pay = Cmp.is_eq(Word.cmp(256n, amount, w))
      +charge = Cmp.is_eq(Word.cmp(256n, cost, fee))
      +found = Bool.pick(D.Identity, String.eq(name, id) && pay && charge, D.Same{}, D.Conflict{})
      +spec = Bool.pick(D.Identity, String.eq(name, id) && Nat.is_eq(W.value(amount), W.value(w)) && Nat.is_eq(W.value(cost), W.value(fee)), D.Same{}, D.Conflict{})
      %S.eq_refl_sym(code) : {Bool.pick(Unit -> D.Identity, _, _ => Bool.pick(D.Identity, String.eq(name, id) && Cmp.is_eq(Word.cmp(256n, amount, w)) && Cmp.is_eq(Word.cmp(256n, cost, fee)), D.Same{}, D.Conflict{}), _ => D.lookup(after, id, w, fee, code))(Unit{}) == spec : D.Identity}
      %L.word_cmp_nat(256n, amount, w) : {found == Bool.pick(D.Identity, String.eq(name, id) && Cmp.is_eq(_) && Nat.is_eq(W.value(cost), W.value(fee)), D.Same{}, D.Conflict{}) : D.Identity}
      %L.word_cmp_nat(256n, cost, fee) : {found == Bool.pick(D.Identity, String.eq(name, id) && pay && Cmp.is_eq(_), D.Same{}, D.Conflict{}) : D.Identity}
      {==}
    case D.Entry{_, +a, +b, +c, +key, _} <> +rest:
      +same = String.eq(key, code)
      +xs = join(rest, D.Entry{t, name, amount, cost, code, ps} <> after)
      +tail = D.lookup(xs, id, w, fee, code)
      +found = Bool.pick(D.Identity, String.eq(a, id) && Cmp.is_eq(Word.cmp(256n, b, w)) && Cmp.is_eq(Word.cmp(256n, c, fee)), D.Same{}, D.Conflict{})
      +spec = Bool.pick(D.Identity, String.eq(name, id) && Nat.is_eq(W.value(amount), W.value(w)) && Nat.is_eq(W.value(cost), W.value(fee)), D.Same{}, D.Conflict{})
      Equal.trans(D.Identity, Bool.pick(Unit -> D.Identity, same, _ => found, _ => tail)(Unit{}), tail, spec,
        skip(same, found, tail, B.eq_true_of_and_left(Bool.not(same), absent(rest, code), first)),
        identity(rest, after, t, name, amount, cost, id, w, fee, code, ps, B.eq_true_of_and_right(Bool.not(same), absent(rest, code), first)))

law replay:
  for +xs: D.Entries
  for +cap: Word(256n)
  for +budget: Word(256n)
  for +t: Nat
  for +id: String
  for +w: Word(256n)
  for +fee: Word(256n)
  for +code: String
  for +ps: D.Points
  for +time: N.le(D.last(xs), t)
  for +key: {D.lookup(xs, id, w, fee, code) == D.Same{} : D.Identity}
  {D.reserve(xs, cap, budget, D.Entry{t, id, w, fee, code, ps}) == D.Duplicate{} : D.Outcome}

def replay(xs, cap, budget, t, id, w, fee, code, ps, time, key):
  +dest = D.target(id, fee)
  +next : D.Entries = D.Entry{t, id, w, fee, code, ps} <> xs
  +out = D.budgets(String.eq(id, dest), next, t, id, dest, cap, budget)
  %Equal.sym(Bool, Nat.is_le(D.last(xs), t), True{}, time) :
    {D.decide(_, D.lookup(xs, id, w, fee, code), _ => out) == D.Duplicate{} : D.Outcome}
  %Equal.sym(D.Identity, D.lookup(xs, id, w, fee, code), D.Same{}, key) :
    {D.decide(True{}, _, _ => out) == D.Duplicate{} : D.Outcome}
  {==}

law conflict:
  for +xs: D.Entries
  for +cap: Word(256n)
  for +budget: Word(256n)
  for +t: Nat
  for +id: String
  for +w: Word(256n)
  for +fee: Word(256n)
  for +code: String
  for +ps: D.Points
  for +time: N.le(D.last(xs), t)
  for +key: {D.lookup(xs, id, w, fee, code) == D.Conflict{} : D.Identity}
  {D.reserve(xs, cap, budget, D.Entry{t, id, w, fee, code, ps}) == D.Refuse{"conflicting reservation identity"} : D.Outcome}

def conflict(xs, cap, budget, t, id, w, fee, code, ps, time, key):
  +dest = D.target(id, fee)
  +next : D.Entries = D.Entry{t, id, w, fee, code, ps} <> xs
  +out = D.budgets(String.eq(id, dest), next, t, id, dest, cap, budget)
  %Equal.sym(Bool, Nat.is_le(D.last(xs), t), True{}, time) :
    {D.decide(_, D.lookup(xs, id, w, fee, code), _ => out) == D.Refuse{"conflicting reservation identity"} : D.Outcome}
  %Equal.sym(D.Identity, D.lookup(xs, id, w, fee, code), D.Conflict{}, key) :
    {D.decide(True{}, _, _ => out) == D.Refuse{"conflicting reservation identity"} : D.Outcome}
  {==}

def additions(~daily: String -> Word(256n), attempts: D.Entries, +xs: D.Entries, +acc: D.Entries) -> D.Entries:
  match attempts:
    case Nil{}:
      acc
    case +e <> rest:
      additions(~daily, rest, xs, D.apply(attempt(~daily, join(acc, xs), e), acc, e))

def extend(+out: D.Outcome, +xs: D.Entries, +acc: D.Entries, +e: D.Entry) ->
  {join(D.apply(out, acc, e), xs) == D.apply(out, join(acc, xs), e) : D.Entries}:
  match out:
    case D.Append{}:
      {==}
    case D.Duplicate{}:
      {==}
    case D.Refuse{_}:
      {==}

law prefix:
  for ~daily: String -> Word(256n)
  for +attempts: D.Entries
  for +xs: D.Entries
  for +acc: D.Entries
  {trace(~daily, attempts, join(acc, xs)) == join(additions(~daily, attempts, xs, acc), xs) : D.Entries}

def prefix(daily, attempts, xs, acc):
  match attempts:
    case Nil{}:
      {==}
    case +e <> +rest:
      +out = attempt(~daily, join(acc, xs), e)
      +next = D.apply(out, acc, e)
      %extend(out, xs, acc, e) : {trace(~daily, rest, _) == join(additions(~daily, rest, xs, next), xs) : D.Entries}
      prefix(~daily, rest, xs, next)

def word(+sep: Char, s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{c, rest}: Bool.not(Char.is_eq(c, sep)) && word(sep, rest)

def word_prefix(+sep: Char, +s: String, +tail: String, +x: String, +xs: RP.Lines, +safe: {word(sep, s) == True{} : Bool}, +end: {String.split(tail, sep) == x <> xs : RP.Lines}) ->
  {String.split(s ++ tail, sep) == (s ++ x) <> xs : RP.Lines}:
  match s:
    case SNil{}:
      end
    case SCon{+c, +rest}:
      +keep = Bool.not(Char.is_eq(c, sep))
      +ih = word_prefix(sep, rest, tail, x, xs, B.eq_true_of_and_right(keep, word(sep, rest), safe), end)
      Equal.trans(RP.Lines, String.split(SCon{c, rest ++ tail}, sep), String.split.push(c, String.split(rest ++ tail, sep)), SCon{c, rest ++ x} <> xs,
        RP.push(c, String.split(rest ++ tail, sep), Char.is_eq(c, sep), B.eq_true_of_and_left(keep, word(sep, rest), safe)),
        Equal.cong(RP.Lines, RP.Lines, ys => String.split.push(c, ys), String.split(rest ++ tail, sep), (rest ++ x) <> xs, ih))

def split(+sep: Char, +cut_here: {Char.is_eq(sep, sep) == True{} : Bool}, +s: String, +tail: String, +fields: RP.Lines, +safe: {word(sep, s) == True{} : Bool},
  +end: {String.split(tail, sep) == fields : RP.Lines}) ->
  {String.split(s ++ (SCon{sep, tail}), sep) == s <> fields : RP.Lines}:
  +cut : {String.split(SCon{sep, tail}, sep) == "" <> fields : RP.Lines} =
    (%Equal.sym(Bool, Char.is_eq(sep, sep), True{}, cut_here) : {String.split.fin(sep, String.split(tail, sep), _) == "" <> fields : RP.Lines}
     Equal.cong(RP.Lines, RP.Lines, l => "" <> l, String.split(tail, sep), fields, end))
  +p = word_prefix(sep, s, SCon{sep, tail}, "", fields, safe, cut)
  Equal.trans(RP.Lines, String.split(s ++ (SCon{sep, tail}), sep), (s ++ "") <> fields, s <> fields, p,
    Equal.cong(String, RP.Lines, x => x <> fields, s ++ "", s, RP.empty(s)))

def final_word(+sep: Char, +s: String, +ok: {word(sep, s) == True{} : Bool}) -> {String.split(s, sep) == [s] : RP.Lines}:
  +e = word_prefix(sep, s, "", "", [], ok, {==})
  Equal.trans(RP.Lines, String.split(s, sep), String.split(s ++ "", sep), [s],
    Equal.cong(String, RP.Lines, x => String.split(x, sep), s, s ++ "", Equal.sym(String, s ++ "", s, RP.empty(s))),
    Equal.trans(RP.Lines, String.split(s ++ "", sep), [s ++ ""], [s], e, Equal.cong(String, RP.Lines, x => [x], s ++ "", s, RP.empty(s))))

def commas(ps: D.Points) -> Bool:
  match ps:
    case Nil{}: True{}
    case p <> rest: word(',', p) && commas(rest)

def csv(+rest: D.Points, +p: String, +ok: P.yes(commas(p <> rest))) ->
  {String.split(String.join(p <> rest, ","), ',') == p <> rest : D.Points}:
  match rest:
    case Nil{}: final_word(',', p, P.left(word(',', p), True{}, ok))
    case +q <> +qs:
      +tail = commas(q <> qs)
      split(',', {==}, p, String.join(q <> qs, ","), q <> qs, P.left(word(',', p), tail, ok),
        csv(qs, q, P.right(word(',', p), tail, ok)))

def suffix(+ps: D.Points, +code: String, +hc: P.yes(word(' ', code)), +hs: P.yes(word(' ', String.join(ps, ","))),
  +hp: P.yes(commas(ps)), +a: String, +id: String, +b: String, +c: String) ->
  {D.entry(a <> id <> b <> c <> String.split(D.suffix(code, ps), ' ')) == D.fields(Nat.read(a), id, R.limit(b), R.limit(c), code, ps) : Maybe<&2, D.Entry>}:
  match ps:
    case Nil{}:
      %Equal.sym(D.Points, String.split(code, ' '), [code], final_word(' ', code, hc)) :
        {D.entry(a <> id <> b <> c <> _) == D.fields(Nat.read(a), id, R.limit(b), R.limit(c), code, []) : Maybe<&2, D.Entry>}
      {==}
    case +p <> +rest:
      +s = String.join(p <> rest, ",")
      +parts = split(' ', {==}, code, s, [s], hc, final_word(' ', s, hs))
      %Equal.sym(D.Points, String.split(code ++ (" " ++ s), ' '), [code, s], parts) :
        {D.entry(a <> id <> b <> c <> _) == D.fields(Nat.read(a), id, R.limit(b), R.limit(c), code, p <> rest) : Maybe<&2, D.Entry>}
      %csv(rest, p, hp) : {D.fields(Nat.read(a), id, R.limit(b), R.limit(c), code, String.split(s, ',')) == D.fields(Nat.read(a), id, R.limit(b), R.limit(c), code, _) : Maybe<&2, D.Entry>}
      {==}

def readable(e: D.Entry) -> Type:
  D.Entry{+t, id, +w, +fee, code, +ps} = e
  ({word(' ', Nat.show(t)) == True{} : Bool} & {word(' ', id) == True{} : Bool}) &
  {word(' ', F.decimal(w)) == True{} : Bool} & {word(' ', F.decimal(fee)) == True{} : Bool} & P.yes(word(' ', code)) & P.yes(word(' ', String.join(ps, ","))) & P.yes(commas(ps))

def short_time(e: D.Entry) -> Data:
  D.Entry{t, _, _, _, _, _} = e
  N.le(String.length(Nat.show(t)), 10n)

def entry(+e: D.Entry, h: readable(e), size: short_time(e)) -> {D.entry(String.split(D.line(e), ' ')) == Some{e} : Maybe<&2, D.Entry>}:
  match e:
    case D.Entry{+t, +id, +w, +fee, +code, +ps}:
      ((ht, hi), hw, hf, hc, hs, hp) = h
      +rt = Decimal.timestamp(t, size)
      +a = Nat.show(t)
      +b = F.decimal(w)
      +c = F.decimal(fee)
      +tail = D.suffix(code, ps)
      +parts = String.split(tail, ' ')
      +cost = c ++ (" " ++ tail)
      +p = split(' ', {==}, b, cost, c <> parts, hw, split(' ', {==}, c, tail, parts, hf, {==}))
      +q = split(' ', {==}, id, b ++ (" " ++ cost), b <> c <> parts, hi, p)
      +r = split(' ', {==}, a, id ++ (" " ++ (b ++ (" " ++ cost))), id <> b <> c <> parts, ht, q)
      +x : D.Entry = D.Entry{t, id, w, fee, code, ps}
      %Equal.sym(RP.Lines, String.split(D.line(x), ' '), a <> id <> b <> c <> parts, r) : {D.entry(_) == Some{x} : Maybe<&2, D.Entry>}
      %Equal.sym(Maybe<&2, D.Entry>, D.entry(a <> id <> b <> c <> parts), D.fields(Nat.read(a), id, R.limit(b), R.limit(c), code, ps),
        suffix(ps, code, hc, hs, hp, a, id, b, c)) : {_ == Some{x} : Maybe<&2, D.Entry>}
      %Equal.sym(Maybe<&2, Nat>, Nat.read(a), Some{t}, rt) : {D.fields(_, id, R.limit(b), R.limit(c), code, ps) == Some{x} : Maybe<&2, D.Entry>}
      %Equal.sym(Maybe<&2, Word(256n)>, R.limit(b), Some{w}, Decimal.roundtrip(w)) : {D.fields(Some{t}, id, _, R.limit(c), code, ps) == Some{x} : Maybe<&2, D.Entry>}
      %Equal.sym(Maybe<&2, Word(256n)>, R.limit(c), Some{fee}, Decimal.roundtrip(fee)) : {D.fields(Some{t}, id, Some{w}, _, code, ps) == Some{x} : Maybe<&2, D.Entry>}
      {==}

def numbers(xs: D.Entries) -> Type:
  match xs:
    case Nil{}:
      Unit
    case e <> rest:
      readable(e) & numbers(rest)

def full(+xs: D.Entries, +s: String, +ss: RP.Lines) -> {List.is_empty(&2, String, D.lines(xs, s <> ss)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +e <> +rest:
      full(rest, D.line(e), s <> ss)

def decode(+xs: D.Entries, +s: String, +ss: RP.Lines, h: numbers(xs), +seen: Map<&2, Unit>, +ok: {D.valid(xs, seen) == True{} : Bool}) ->
  {D.decode(D.lines(xs, s <> ss), Some{[]}) == D.decode(s <> ss, Some{xs}) : Maybe<&2, D.Entries>}:
  match xs:
    case Nil{}:
      {==}
    case D.Entry{+t, +id, +w, +fee, +code, +ps} <> +rest:
      (head, tail) = h
      +e : D.Entry = D.Entry{t, id, w, fee, code, ps}
      +next = Map.put(&2, Unit, seen, code, Unit{})
      +left = D.points_ok(id, ps) && R.hex(code, 64n) && Q.identified(String.split(id, ':'))
      +short = Nat.is_le(String.length(Nat.show(t)), 10n)
      +ordered = Nat.is_le(D.last(rest), t)
      +fresh = D.unseen(Map.has(&2, Unit, seen, code))
      +valid = D.valid(rest, next)
      +prefix = B.eq_true_of_and_left(((left && short) && ordered) && fresh, valid, ok)
      +bound = B.eq_true_of_and_right(left, short, B.eq_true_of_and_left(left && short, ordered,
        B.eq_true_of_and_left((left && short) && ordered, fresh, prefix)))
      +remaining = B.eq_true_of_and_right(((left && short) && ordered) && fresh, valid, ok)
      +line = D.line(e)
      +before = D.lines(rest, line <> s <> ss)
      +read = D.entry(String.split(line, ' '))
      Equal.trans(Maybe<&2, D.Entries>, D.decode(before, Some{[]}), D.decode(line <> s <> ss, Some{rest}),
        D.decode(s <> ss, Some{e <> rest}), decode(rest, line, s <> ss, tail, next, remaining),
        Equal.cong(Maybe<&2, D.Entry>, Maybe<&2, D.Entries>, m => D.decode(s <> ss, D.push(m, Some{rest})), read, Some{e}, entry(e, head, bound)))

law roundtrip:
  for +xs: D.Entries
  for +ok: {D.valid(xs, MTip{}) == True{} : Bool}
  for +safe: {R.safe(D.lines(xs, [""])) == True{} : Bool}
  for proof: numbers(xs)
  {D.parse(D.show(xs)) == Some{xs} : Maybe<&2, D.Entries>}

def roundtrip(xs, ok, safe, proof):
  +s = D.show(xs)
  +ls = D.lines(xs, [""])
  +joined = RP.nonempty(ls, safe, full(xs, "", []))
  %Equal.sym(RP.Lines, String.lines(s), ls, joined) : {D.verify(D.decode(_, Some{[]}), s) == Some{xs} : Maybe<&2, D.Entries>}
  %Equal.sym(Maybe<&2, D.Entries>, D.decode(ls, Some{[]}), Some{xs}, decode(xs, "", [], proof, MTip{}, ok)) : {D.verify(_, s) == Some{xs} : Maybe<&2, D.Entries>}
  %Equal.sym(Bool, D.valid(xs, MTip{}), True{}, ok) : {D.accept(Bool.and(_, String.eq(s, s)), xs) == Some{xs} : Maybe<&2, D.Entries>}
  %S.eq_refl_sym(s) : {D.accept(_, xs) == Some{xs} : Maybe<&2, D.Entries>}
  {==}

def evidence(m: Maybe<&2, D.Entries>, s: String) -> Type:
  match m:
    case None{}:
      Unit
    case Some{f}:
      {D.show(f) == s : String}

def accepted(ok: Bool, +f: D.Entries, +s: String, +e: {Bool.and(D.valid(f, MTip{}), String.eq(D.show(f), s)) == ok : Bool}) -> evidence(D.accept(ok, f), s):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      S.eq_of_eq_true(D.show(f), s, B.eq_true_of_and_right(D.valid(f, MTip{}), String.eq(D.show(f), s), e))

def verified(+m: Maybe<&2, D.Entries>, +s: String) -> evidence(D.verify(m, s), s):
  match m:
    case None{}:
      Unit{}
    case Some{+f}:
      accepted(Bool.and(D.valid(f, MTip{}), String.eq(D.show(f), s)), f, s, {==})

law canonical:
  for +s: String
  for +f: D.Entries
  for +parsed: {D.parse(s) == Some{f} : Maybe<&2, D.Entries>}
  {D.show(f) == s : String}

def canonical(s, f, parsed):
  %parsed : evidence(_, s)
  verified(D.decode(String.lines(s), Some{[]}), s)
