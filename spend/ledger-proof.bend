import Base
import ./rules.bend as R
import ./rules-proof.bend as RP
import bend-mathlib@0.8.0.0/bool.bend as B
import ./ledger.bend as D
import ./facts.bend as F
import bend-kit-int@0.2.0.0/int.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/string.bend as S

# Adapted from bend-kit int/add-proof for the pinned hub types.
def carry_test(c: Bool, +r: Nat, +a: Nat, +b: Nat, +m: Nat,
  hr: N.lt(r, m), hb: N.lt(b, m),
  +e: {Nat.add(r, L.scale(c, m)) == Nat.add(a, b) : Nat}) ->
  {Nat.is_lt(r, a) == Bool.not(Nat.is_lt(Nat.add(a, b), m)) : Bool}:
  match c:
    case False{}:
      +eq = Equal.trans(Nat, r, Nat.add(r, 0n), Nat.add(a, b), N.add_zero_sym(r), e)
      +lt = L.lt_rw(Nat.add(a, b), r, m, Equal.sym(Nat, r, Nat.add(a, b), eq), hr)
      %Equal.sym(Bool, Nat.is_lt(Nat.add(a, b), m), True{}, lt) :
        {Nat.is_lt(r, a) == Bool.not(_) : Bool}
      %Equal.sym(Nat, r, Nat.add(a, b), eq) : {Nat.is_lt(_, a) == False{} : Bool}
      N.not_lt_of_le(a, Nat.add(a, b), N.le_add_right(a, b))
    case True{}:
      +lt = N.lt_of_add_lt_add_right(r, a, m,
        L.lt_rw(Nat.add(r, m), Nat.add(a, b), Nat.add(a, m), e, N.add_lt_add_left(b, m, a, hb)))
      +le : N.le(m, Nat.add(a, b)) = (
        %e : N.le(m, _)
        N.le_add_left(m, r)
      )
      %Equal.sym(Bool, Nat.is_lt(Nat.add(a, b), m), False{}, N.not_lt_of_le(m, Nat.add(a, b), le)) :
        {Nat.is_lt(r, a) == Bool.not(_) : Bool}
      lt

def word_add_overflow(+n: Nat, +a: Word(n), +b: Word(n)) ->
  {Cmp.is_lt(Word.cmp(n, Word.add(n, a, b), a)) ==
    Bool.not(Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n))) : Bool}:
  +res = Word.add(n, a, b)
  %Equal.sym(Cmp, Word.cmp(n, res, a), Nat.cmp(Word.to_nat(n, res), Word.to_nat(n, a)),
    L.word_cmp_nat(n, res, a)) : {Cmp.is_lt(_) ==
    Bool.not(Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n))) : Bool}
  carry_test(L.carry(n, a, b, False{}), Word.to_nat(n, res), Word.to_nat(n, a), Word.to_nat(n, b),
    L.pow2(n), L.word_to_nat_lt(n, res), L.word_to_nat_lt(n, b), L.word_adc_nat(n, a, b, False{}))

def value(w: Word(256n)) -> Nat:
  Word.to_nat(256n, w)

def exact(+n: Nat, m: Maybe<&2, Word(n)>, p: Nat) -> Data:
  match m:
    case None{}:
      N.le(L.pow2(n), p)
    case Some{w}:
      {Word.to_nat(n, w) == p : Nat}

def checked(fit: Bool, +n: Nat, +a: Word(n), +b: Word(n),
  +h: {Nat.is_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n)) == fit : Bool}) ->
  exact(n, I.Int.checked(n, (Bool.not(fit), Word.add(n, a, b))), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  match fit:
    case True{}:
      L.word_add_nat(n, a, b, h)
    case False{}:
      N.le_of_not_lt(Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), L.pow2(n), h)

def addition(+n: Nat, +a: Word(n), +b: Word(n)) ->
  exact(n, I.Int.checked(n, I.Int.add_ov(n, False{}, a, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))):
  +sum = Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))
  +fit = Nat.is_lt(sum, L.pow2(n))
  %Equal.sym(Bool, Cmp.is_lt(Word.cmp(n, Word.add(n, a, b), a)), Bool.not(fit), word_add_overflow(n, a, b)) :
    exact(n, I.Int.checked(n, (_, Word.add(n, a, b))), sum)
  checked(fit, n, a, b, {==})

def plus(+n: Nat, w: Word(n), m: Maybe<&2, Word(n)>) -> Maybe<&2, Word(n)>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      I.Int.checked(n, I.Int.add_ov(n, False{}, w, b))

def accumulate(+n: Nat, +w: Word(n), +m: Maybe<&2, Word(n)>, +p: Nat, +h: exact(n, m, p)) ->
  exact(n, plus(n, w, m), Nat.add(Word.to_nat(n, w), p)):
  match m:
    case None{}:
      N.le_trans(L.pow2(n), p, Nat.add(Word.to_nat(n, w), p), h, N.le_add_left(p, Word.to_nat(n, w)))
    case Some{+b}:
      %h : exact(n, plus(n, w, Some{b}), Nat.add(Word.to_nat(n, w), _))
      addition(n, w, b)

def same_add(+w: Word(256n), +m: Maybe<&2, Word(256n)>) -> {plus(256n, w, m) == F.add(w, m) : Maybe<&2, Word(256n)>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def add(+w: Word(256n), +m: Maybe<&2, Word(256n)>, +p: Nat, +h: exact(256n, m, p)) ->
  exact(256n, F.add(w, m), Nat.add(value(w), p)):
  %same_add(w, m) : exact(256n, _, Nat.add(value(w), p))
  accumulate(256n, w, m, p, h)

def contribution(yes: Bool, w: Word(256n), rest: Nat) -> Nat:
  match yes:
    case True{}:
      Nat.add(value(w), rest)
    case False{}:
      rest

def total(xs: D.Entries, +id: String, +now: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case D.Entry{+t, +name, w, +fee, _} <> rest:
      contribution(Bool.and(String.eq(D.target(name, fee), id), D.active(t, now)), fee,
        contribution(Bool.and(String.eq(name, id), D.active(t, now)), w, total(rest, id, now)))

def include(+yes: Bool, +w: Word(256n), +m: Maybe<&2, Word(256n)>, +p: Nat, +h: exact(256n, m, p)) ->
  exact(256n, D.include(yes, w, m), contribution(yes, w, p)):
  match yes:
    case True{}:
      add(w, m, p, h)
    case False{}:
      h

def used(+xs: D.Entries, +id: String, +t: Nat) -> exact(256n, D.used(xs, id, t), total(xs, id, t)):
  match xs:
    case Nil{}:
      L.word_zero_nat(256n)
    case D.Entry{+s, +name, +w, +fee, _} <> +rest:
      +pay = Bool.and(String.eq(name, id), D.active(s, t))
      +m = D.used(rest, id, t)
      +p = total(rest, id, t)
      include(Bool.and(String.eq(D.target(name, fee), id), D.active(s, t)), fee, D.include(pay, w, m), contribution(pay, w, p),
        include(pay, w, m, p, used(rest, id, t)))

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

def overflow(+n: Nat, +p: Nat, +cap: Word(n), +h: exact(n, None{}, p)) ->
  {False{} == Nat.is_le(p, Word.to_nat(n, cap)) : Bool}:
  Equal.sym(Bool, Nat.is_le(p, Word.to_nat(n, cap)), False{}, N.not_le_of_lt(Word.to_nat(n, cap), p,
    N.lt_of_lt_of_le(Word.to_nat(n, cap), L.pow2(n), p, L.word_to_nat_lt(n, cap), h)))

def check(+m: Maybe<&2, Word(256n)>, +p: Nat, +cap: Word(256n), +h: exact(256n, m, p)) ->
  {appended(D.check(m, cap)) == Nat.is_le(p, value(cap)) : Bool}:
  match m:
    case None{}:
      overflow(256n, p, cap, h)
    case Some{+w}:
      %h : {appended(D.check(Some{w}, cap)) == Nat.is_le(_, value(cap)) : Bool}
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
  Nat.is_le(total(next, id, t), value(daily(id)))

def budget(~daily: String -> Word(256n), +next: D.Entries, +t: Nat, +id: String) ->
  {appended(D.check(D.used(next, id, t), daily(id))) == fits(~daily, next, t, id) : Bool}:
  check(D.used(next, id, t), total(next, id, t), daily(id), used(next, id, t))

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
  D.Entry{t, +name, w, +fee, code} = e
  D.reserve(xs, daily(name), daily(D.target(name, fee)), D.Entry{t, name, w, fee, code})

law fresh_exactly:
  for ~daily: String -> Word(256n)
  for +xs: D.Entries
  for +t: Nat
  for +id: String
  for +w: Word(256n)
  for +fee: Word(256n)
  for +code: String
  for +time: N.le(D.last(xs), t)
  for +fresh: {D.lookup(xs, id, w, fee, code) == D.Fresh{} : D.Identity}
  {appended(attempt(~daily, xs, D.Entry{t, id, w, fee, code})) == Bool.and(
    fits(~daily, D.Entry{t, id, w, fee, code} <> xs, t, id), fits(~daily, D.Entry{t, id, w, fee, code} <> xs, t, D.target(id, fee))) : Bool}

def fresh_exactly(daily, xs, t, id, w, fee, code, time, fresh):
  +dest = D.target(id, fee)
  +next : D.Entries = D.Entry{t, id, w, fee, code} <> xs
  +out = D.budgets(String.eq(id, dest), next, t, id, dest, daily(id), daily(dest))
  +ok = Bool.and(fits(~daily, next, t, id), fits(~daily, next, t, dest))
  %Equal.sym(Bool, Nat.is_le(D.last(xs), t), True{}, time) :
    {appended(D.decide(_, D.lookup(xs, id, w, fee, code), _ => out)) == ok : Bool}
  %Equal.sym(D.Identity, D.lookup(xs, id, w, fee, code), D.Fresh{}, fresh) :
    {appended(D.decide(True{}, _, _ => out)) == ok : Bool}
  budgets(~daily, String.eq(id, dest), next, t, id, dest, {==})

def shrink(same: Bool, before: Bool, after: Bool, +w: Word(256n), +x: Nat, +y: Nat, +h: N.le(y, x),
  implies: {after == True{} : Bool} -> {before == True{} : Bool}) ->
  N.le(contribution(Bool.and(same, after), w, y), contribution(Bool.and(same, before), w, x)):
  match same before after:
    case False{} _ _:
      h
    case True{} False{} False{}:
      h
    case True{} False{} True{}:
      %Equal.sym(Bool, False{}, True{}, implies({==})) : N.le(Nat.add(value(w), y), contribution(_, w, x))
      N.add_le_add_left(y, x, value(w), h)
    case True{} True{} False{}:
      N.le_trans(y, x, Nat.add(value(w), x), h, N.le_add_left(x, value(w)))
    case True{} True{} True{}:
      N.add_le_add_left(y, x, value(w), h)

def decay(+xs: D.Entries, +id: String, +t: Nat, +now: Nat, +later: N.le(t, now)) ->
  N.le(total(xs, id, now), total(xs, id, t)):
  match xs:
    case Nil{}:
      N.le_refl(0n)
    case D.Entry{+s, +name, +w, +fee, _} <> +rest:
      +same = String.eq(name, id)
      +a = D.active(s, t)
      +b = D.active(s, now)
      +x = total(rest, id, t)
      +y = total(rest, id, now)
      +h = shrink(same, a, b, w, x, y, decay(rest, id, t, now, later), z => N.lt_of_le_of_lt(t, now, Nat.add(s, 86400n), later, z))
      shrink(String.eq(D.target(name, fee), id), a, b, fee, contribution(Bool.and(same, a), w, x), contribution(Bool.and(same, b), w, y),
        h, z => N.lt_of_le_of_lt(t, now, Nat.add(s, 86400n), later, z))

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

def at_last(~daily: String -> Word(256n), +xs: D.Entries, +id: String) -> Data:
  N.le(total(xs, id, D.last(xs)), value(daily(id)))

def later(~daily: String -> Word(256n), +xs: D.Entries, +id: String, +t: Nat, +time: N.le(D.last(xs), t),
  +h: at_last(~daily, xs, id)) -> N.le(total(xs, id, t), value(daily(id))):
  N.le_trans(total(xs, id, t), total(xs, id, D.last(xs)), value(daily(id)), decay(xs, id, D.last(xs), t, time), h)

def inserted(~daily: String -> Word(256n), +pay: Bool, +cost: Bool, +xs: D.Entries, +id: String, +t: Nat, +name: String,
  +w: Word(256n), +fee: Word(256n), +code: String, +a: {String.eq(name, id) == pay : Bool}, +b: {String.eq(D.target(name, fee), id) == cost : Bool},
  +old: {fits(~daily, xs, t, id) == True{} : Bool},
  +ok: {Bool.and(fits(~daily, D.Entry{t, name, w, fee, code} <> xs, t, name), fits(~daily, D.Entry{t, name, w, fee, code} <> xs, t, D.target(name, fee))) == True{} : Bool}) ->
  {fits(~daily, D.Entry{t, name, w, fee, code} <> xs, t, id) == True{} : Bool}:
  match pay cost:
    case True{} _:
      +next : D.Entries = D.Entry{t, name, w, fee, code} <> xs
      %S.eq_of_eq_true(name, id, a) : {fits(~daily, next, t, _) == True{} : Bool}
      B.eq_true_of_and_left(fits(~daily, next, t, name), fits(~daily, next, t, D.target(name, fee)), ok)
    case False{} True{}:
      +next : D.Entries = D.Entry{t, name, w, fee, code} <> xs
      %S.eq_of_eq_true(D.target(name, fee), id, b) : {fits(~daily, next, t, _) == True{} : Bool}
      B.eq_true_of_and_right(fits(~daily, next, t, name), fits(~daily, next, t, D.target(name, fee)), ok)
    case False{} False{}:
      +p = total(xs, id, t)
      +active = D.active(t, t)
      %Equal.sym(Bool, String.eq(D.target(name, fee), id), False{}, b) :
        N.le(contribution(Bool.and(_, active), fee, contribution(Bool.and(String.eq(name, id), active), w, p)), value(daily(id)))
      %Equal.sym(Bool, String.eq(name, id), False{}, a) : N.le(contribution(Bool.and(_, active), w, p), value(daily(id)))
      old

def permitted(~daily: String -> Word(256n), +xs: D.Entries, +id: String, +t: Nat, +name: String, +w: Word(256n), +fee: Word(256n), +code: String,
  +h: at_last(~daily, xs, id), proof: N.le(D.last(xs), t) & {appended(D.budgets(String.eq(name, D.target(name, fee)),
    D.Entry{t, name, w, fee, code} <> xs, t, name, D.target(name, fee), daily(name), daily(D.target(name, fee)))) == True{} : Bool}) ->
  at_last(~daily, D.Entry{t, name, w, fee, code} <> xs, id):
  (time, fit) = proof
  +next : D.Entries = D.Entry{t, name, w, fee, code} <> xs
  +dest = D.target(name, fee)
  +same = String.eq(name, dest)
  +checked = D.budgets(same, next, t, name, dest, daily(name), daily(dest))
  +ok = Bool.and(fits(~daily, next, t, name), fits(~daily, next, t, dest))
  +both_fit = Equal.trans(Bool, ok, appended(checked), True{}, Equal.sym(Bool, appended(checked), ok, budgets(~daily, same, next, t, name, dest, {==})), fit)
  inserted(~daily, String.eq(name, id), String.eq(dest, id), xs, id, t, name, w, fee, code, {==}, {==}, later(~daily, xs, id, t, time, h), both_fit)

def step(~daily: String -> Word(256n), +out: D.Outcome, +xs: D.Entries, +id: String, +t: Nat, +name: String, +w: Word(256n), +fee: Word(256n), +code: String,
  +h: at_last(~daily, xs, id), +eq: {attempt(~daily, xs, D.Entry{t, name, w, fee, code}) == out : D.Outcome}) ->
  at_last(~daily, D.apply(out, xs, D.Entry{t, name, w, fee, code}), id):
  match out:
    case D.Duplicate{}:
      h
    case D.Refuse{_}:
      h
    case D.Append{}:
      +e : D.Entry = D.Entry{t, name, w, fee, code}
      +next : D.Entries = e <> xs
      +dest = D.target(name, fee)
      +same = String.eq(name, dest)
      +checked = D.budgets(same, next, t, name, dest, daily(name), daily(dest))
      +yes = Equal.cong(D.Outcome, Bool, appended, attempt(~daily, xs, e), D.Append{}, eq)
      permitted(~daily, xs, id, t, name, w, fee, code, h,
        permits(Nat.is_le(D.last(xs), t), D.lookup(xs, name, w, fee, code), checked, yes))

def trace(~daily: String -> Word(256n), attempts: D.Entries, +xs: D.Entries) -> D.Entries:
  match attempts:
    case Nil{}:
      xs
    case +e <> rest:
      trace(~daily, rest, D.apply(attempt(~daily, xs, e), xs, e))

def invariant(~daily: String -> Word(256n), +attempts: D.Entries, +xs: D.Entries, +id: String, +h: at_last(~daily, xs, id)) ->
  at_last(~daily, trace(~daily, attempts, xs), id):
  match attempts:
    case Nil{}:
      h
    case D.Entry{+t, +name, +w, +fee, +code} <> +rest:
      +e : D.Entry = D.Entry{t, name, w, fee, code}
      +out = attempt(~daily, xs, e)
      invariant(~daily, rest, D.apply(out, xs, e), id, step(~daily, out, xs, id, t, name, w, fee, code, h, {==}))

law rolling_cap:
  for ~daily: String -> Word(256n)
  for +attempts: D.Entries
  for +xs: D.Entries
  for +id: String
  for +now: Nat
  for +initial: at_last(~daily, xs, id)
  for +time: N.le(D.last(trace(~daily, attempts, xs)), now)
  N.le(total(trace(~daily, attempts, xs), id, now), value(daily(id)))

def rolling_cap(daily, attempts, xs, id, now, initial, time):
  later(~daily, trace(~daily, attempts, xs), id, now, time, invariant(~daily, attempts, xs, id, initial))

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
    case D.Entry{_, _, _, _, key} <> rest:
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
  for +first: {absent(before, code) == True{} : Bool}
  {D.lookup(join(before, D.Entry{t, name, amount, cost, code} <> after), id, w, fee, code) ==
    Bool.pick(D.Identity, String.eq(name, id) && Nat.is_eq(value(amount), value(w)) && Nat.is_eq(value(cost), value(fee)), D.Same{}, D.Conflict{}) : D.Identity}

def identity(before, after, t, name, amount, cost, id, w, fee, code, first):
  match before:
    case Nil{}:
      +pay = Cmp.is_eq(Word.cmp(256n, amount, w))
      +charge = Cmp.is_eq(Word.cmp(256n, cost, fee))
      +found = Bool.pick(D.Identity, String.eq(name, id) && pay && charge, D.Same{}, D.Conflict{})
      +spec = Bool.pick(D.Identity, String.eq(name, id) && Nat.is_eq(value(amount), value(w)) && Nat.is_eq(value(cost), value(fee)), D.Same{}, D.Conflict{})
      %S.eq_refl_sym(code) : {Bool.pick(Unit -> D.Identity, _, _ => Bool.pick(D.Identity, String.eq(name, id) && Cmp.is_eq(Word.cmp(256n, amount, w)) && Cmp.is_eq(Word.cmp(256n, cost, fee)), D.Same{}, D.Conflict{}), _ => D.lookup(after, id, w, fee, code))(Unit{}) == spec : D.Identity}
      %L.word_cmp_nat(256n, amount, w) : {found == Bool.pick(D.Identity, String.eq(name, id) && Cmp.is_eq(_) && Nat.is_eq(value(cost), value(fee)), D.Same{}, D.Conflict{}) : D.Identity}
      %L.word_cmp_nat(256n, cost, fee) : {found == Bool.pick(D.Identity, String.eq(name, id) && pay && Cmp.is_eq(_), D.Same{}, D.Conflict{}) : D.Identity}
      {==}
    case D.Entry{_, +a, +b, +c, +key} <> +rest:
      +same = String.eq(key, code)
      +xs = join(rest, D.Entry{t, name, amount, cost, code} <> after)
      +tail = D.lookup(xs, id, w, fee, code)
      +found = Bool.pick(D.Identity, String.eq(a, id) && Cmp.is_eq(Word.cmp(256n, b, w)) && Cmp.is_eq(Word.cmp(256n, c, fee)), D.Same{}, D.Conflict{})
      +spec = Bool.pick(D.Identity, String.eq(name, id) && Nat.is_eq(value(amount), value(w)) && Nat.is_eq(value(cost), value(fee)), D.Same{}, D.Conflict{})
      Equal.trans(D.Identity, Bool.pick(Unit -> D.Identity, same, _ => found, _ => tail)(Unit{}), tail, spec,
        skip(same, found, tail, B.eq_true_of_and_left(Bool.not(same), absent(rest, code), first)),
        identity(rest, after, t, name, amount, cost, id, w, fee, code, B.eq_true_of_and_right(Bool.not(same), absent(rest, code), first)))

law replay:
  for +xs: D.Entries
  for +cap: Word(256n)
  for +budget: Word(256n)
  for +t: Nat
  for +id: String
  for +w: Word(256n)
  for +fee: Word(256n)
  for +code: String
  for +time: N.le(D.last(xs), t)
  for +key: {D.lookup(xs, id, w, fee, code) == D.Same{} : D.Identity}
  {D.reserve(xs, cap, budget, D.Entry{t, id, w, fee, code}) == D.Duplicate{} : D.Outcome}

def replay(xs, cap, budget, t, id, w, fee, code, time, key):
  +dest = D.target(id, fee)
  +next : D.Entries = D.Entry{t, id, w, fee, code} <> xs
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
  for +time: N.le(D.last(xs), t)
  for +key: {D.lookup(xs, id, w, fee, code) == D.Conflict{} : D.Identity}
  {D.reserve(xs, cap, budget, D.Entry{t, id, w, fee, code}) == D.Refuse{"conflicting reservation identity"} : D.Outcome}

def conflict(xs, cap, budget, t, id, w, fee, code, time, key):
  +dest = D.target(id, fee)
  +next : D.Entries = D.Entry{t, id, w, fee, code} <> xs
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

def word(s: String) -> Bool:
  R.all(c => Bool.not(Char.is_eq(c, ' ')), s)

def word_prefix(+s: String, +tail: String, +x: String, +xs: RP.Lines, +safe: {word(s) == True{} : Bool}, +end: {String.split(tail, ' ') == x <> xs : RP.Lines}) ->
  {String.split(s ++ tail, ' ') == (s ++ x) <> xs : RP.Lines}:
  match s:
    case SNil{}:
      end
    case SCon{+c, +rest}:
      +keep = Bool.not(Char.is_eq(c, ' '))
      +ih = word_prefix(rest, tail, x, xs, B.eq_true_of_and_right(keep, word(rest), safe), end)
      Equal.trans(RP.Lines, String.split(SCon{c, rest ++ tail}, ' '), String.split.push(c, String.split(rest ++ tail, ' ')), SCon{c, rest ++ x} <> xs,
        RP.push(c, String.split(rest ++ tail, ' '), Char.is_eq(c, ' '), B.eq_true_of_and_left(keep, word(rest), safe)),
        Equal.cong(RP.Lines, RP.Lines, ys => String.split.push(c, ys), String.split(rest ++ tail, ' '), (rest ++ x) <> xs, ih))

def split(+s: String, +tail: String, +fields: RP.Lines, +safe: {word(s) == True{} : Bool},
  +end: {String.split(tail, ' ') == fields : RP.Lines}) ->
  {String.split(s ++ (" " ++ tail), ' ') == s <> fields : RP.Lines}:
  +cut = Equal.cong(RP.Lines, RP.Lines, l => "" <> l, String.split(tail, ' '), fields, end)
  +p = word_prefix(s, " " ++ tail, "", fields, safe, cut)
  Equal.trans(RP.Lines, String.split(s ++ (" " ++ tail), ' '), (s ++ "") <> fields, s <> fields, p,
    Equal.cong(String, RP.Lines, x => x <> fields, s ++ "", s, RP.empty(s)))

def final_word(+s: String, +ok: {word(s) == True{} : Bool}) -> {String.split(s, ' ') == [s] : RP.Lines}:
  +e = word_prefix(s, "", "", [], ok, {==})
  Equal.trans(RP.Lines, String.split(s, ' '), String.split(s ++ "", ' '), [s],
    Equal.cong(String, RP.Lines, x => String.split(x, ' '), s, s ++ "", Equal.sym(String, s ++ "", s, RP.empty(s))),
    Equal.trans(RP.Lines, String.split(s ++ "", ' '), [s ++ ""], [s], e, Equal.cong(String, RP.Lines, x => [x], s ++ "", s, RP.empty(s))))

def readable(e: D.Entry) -> Type:
  D.Entry{+t, id, +w, +fee, code} = e
  ({word(Nat.show(t)) == True{} : Bool} & {word(id) == True{} : Bool}) &
  (({word(F.decimal(w)) == True{} : Bool} & {word(F.decimal(fee)) == True{} : Bool} & {word(code) == True{} : Bool}) &
  ({Nat.read(Nat.show(t)) == Some{t} : Maybe<&2, Nat>} & {R.limit(F.decimal(w)) == Some{w} : Maybe<&2, Word(256n)>} & {R.limit(F.decimal(fee)) == Some{fee} : Maybe<&2, Word(256n)>}))

def entry(+e: D.Entry, h: readable(e)) -> {D.entry(String.split(D.line(e), ' ')) == Some{e} : Maybe<&2, D.Entry>}:
  match e:
    case D.Entry{+t, +id, +w, +fee, +code}:
      ((ht, hi), ((hw, hf, hc), (rt, rw, rf))) = h
      +a = Nat.show(t)
      +b = F.decimal(w)
      +c = F.decimal(fee)
      +cost = c ++ (" " ++ code)
      +p = split(b, cost, [c, code], hw, split(c, code, [code], hf, final_word(code, hc)))
      +q = split(id, b ++ (" " ++ cost), [b, c, code], hi, p)
      +r = split(a, id ++ (" " ++ (b ++ (" " ++ cost))), [id, b, c, code], ht, q)
      +x : D.Entry = D.Entry{t, id, w, fee, code}
      %Equal.sym(RP.Lines, String.split(D.line(x), ' '), [a, id, b, c, code], r) : {D.entry(_) == Some{x} : Maybe<&2, D.Entry>}
      %Equal.sym(Maybe<&2, Nat>, Nat.read(a), Some{t}, rt) : {D.fields(_, id, R.limit(b), R.limit(c), code) == Some{x} : Maybe<&2, D.Entry>}
      %Equal.sym(Maybe<&2, Word(256n)>, R.limit(b), Some{w}, rw) : {D.fields(Some{t}, id, _, R.limit(c), code) == Some{x} : Maybe<&2, D.Entry>}
      %Equal.sym(Maybe<&2, Word(256n)>, R.limit(c), Some{fee}, rf) : {D.fields(Some{t}, id, Some{w}, _, code) == Some{x} : Maybe<&2, D.Entry>}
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

def decode(+xs: D.Entries, +s: String, +ss: RP.Lines, h: numbers(xs)) ->
  {D.decode(D.lines(xs, s <> ss), Some{[]}) == D.decode(s <> ss, Some{xs}) : Maybe<&2, D.Entries>}:
  match xs:
    case Nil{}:
      {==}
    case +e <> +rest:
      (head, tail) = h
      +line = D.line(e)
      +before = D.lines(rest, line <> s <> ss)
      +read = D.entry(String.split(line, ' '))
      Equal.trans(Maybe<&2, D.Entries>, D.decode(before, Some{[]}), D.decode(line <> s <> ss, Some{rest}),
        D.decode(s <> ss, Some{e <> rest}), decode(rest, line, s <> ss, tail),
        Equal.cong(Maybe<&2, D.Entry>, Maybe<&2, D.Entries>, m => D.decode(s <> ss, D.push(m, Some{rest})), read, Some{e}, entry(e, head)))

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
  %Equal.sym(Maybe<&2, D.Entries>, D.decode(ls, Some{[]}), Some{xs}, decode(xs, "", [], proof)) : {D.verify(_, s) == Some{xs} : Maybe<&2, D.Entries>}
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
