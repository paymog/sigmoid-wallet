import Base
import ./decimal-proof.bend as Decimal
import bend-mathlib@0.8.0.0/bool.bend as B
import ./ledger.bend as D
import ./facts.bend as F
import ./sum-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/string.bend as S


def contribution(yes: Bool, w: Word(256n), rest: Nat) -> Nat:
  match yes:
    case True{}:
      Nat.add(W.value(w), rest)
    case False{}:
      rest

def include(+yes: Bool, +w: Word(256n), +m: Maybe<&2, Word(256n)>, +p: Nat, +h: Decimal.exact(256n, m, p)) ->
  Decimal.exact(256n, D.include(yes, w, m), contribution(yes, w, p)):
  match yes:
    case True{}:
      W.add(w, m, p, h)
    case False{}:
      h

def debit(e: D.Entry, +id: String, +now: Nat) -> Nat:
  D.Entry{+s, +name, w, +fee, _, _} = e
  contribution(Bool.and(String.eq(D.target(name, fee), id), D.active(s, now)), fee,
    contribution(Bool.and(String.eq(name, id), D.active(s, now)), w, 0n))

def debit_exact(+e: D.Entry, +id: String, +t: Nat) -> Decimal.exact(256n, D.debit(e, id, t), debit(e, id, t)):
  match e:
    case D.Entry{+s, +name, +w, +fee, _, _}:
      +pay = Bool.and(String.eq(name, id), D.active(s, t))
      include(Bool.and(String.eq(D.target(name, fee), id), D.active(s, t)), fee, D.include(pay, w, Some{Word.zero(256n)}), contribution(pay, w, 0n),
        include(pay, w, Some{Word.zero(256n)}, 0n, L.word_zero_nat(256n)))

def amount(m: Maybe<&2, Word(256n)>) -> Nat:
  match m:
    case None{}: 0n
    case Some{w}: W.value(w)

def sub_zero(+x: Nat, +y: Nat, +h: N.le(x, y)) -> {Nat.sub(x, y) == 0n : Nat}:
  match x y:
    case 0n _: {==}
    case 1n+ +a 0n:
      %h : {Nat.sub(1n+a, 0n) == Bool.pick(Nat, _, 0n, 1n+a) : Nat}
      {==}
    case 1n+ +a 1n+ +b: sub_zero(a, b, h)

def difference(+n: Nat, +a: Word(n), +b: Word(n), +ok: Bool, +eq: {Nat.is_le(Word.to_nat(n, b), Word.to_nat(n, a)) == ok : Bool}) ->
  {Word.to_nat(n, Bool.pick(Unit -> Word(n), ok, _ => Word.sub(n, a, b), _ => Word.zero(n))(Unit{})) == Nat.sub(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  match ok:
    case True{}: L.word_sub_nat(n, a, b, eq)
    case False{}:
      +x = Word.to_nat(n, a)
      +y = Word.to_nat(n, b)
      %Equal.sym(Nat, Word.to_nat(n, Word.zero(n)), 0n, L.word_zero_nat(n)) : {_ == Nat.sub(x, y) : Nat}
      Equal.sym(Nat, Nat.sub(x, y), 0n, sub_zero(x, y, N.le_of_lt(x, y, N.lt_of_not_le(y, x, eq))))

def delta(+w: Word(256n), +m: Maybe<&2, Word(256n)>) -> {W.value(D.delta(w, m)) == Nat.sub(W.value(w), amount(m)) : Nat}:
  match m:
    case None{}: Equal.sym(Nat, Nat.sub(W.value(w), 0n), W.value(w), N.sub_zero(W.value(w)))
    case Some{+b}:
      +cmp = Word.cmp(256n, b, w)
      +eq = Equal.cong(Cmp, Bool, Cmp.is_le, cmp, Nat.cmp(W.value(b), W.value(w)), L.word_cmp_nat(256n, b, w))
      difference(256n, w, b, Cmp.is_le(cmp), Equal.sym(Bool, Cmp.is_le(cmp), Nat.is_le(W.value(b), W.value(w)), eq))

def bill(m: Maybe<&2, Word(256n)>, discount: Maybe<&2, Word(256n)>, x: Nat) -> Nat:
  match m:
    case None{}: x
    case Some{_}: Nat.sub(x, amount(discount))

def cost(+e: D.Entry, xs: D.Entries, +id: String, +now: Nat) -> Nat:
  bill(D.debit(e, id, now), D.credit(xs, e, id, now), debit(e, id, now))

def total(xs: D.Entries, +id: String, +now: Nat) -> Nat:
  match xs:
    case Nil{}: 0n
    case e <> +rest: Nat.add(cost(e, rest, id, now), total(rest, id, now))

def failed(+n: Nat, +x: Nat, +y: Nat, +m: Maybe<&2, Word(n)>, +p: Nat, +a: Decimal.exact(n, None{}, x),
  hm: {None{} == m : Maybe<&2, Word(n)>}, hp: {Nat.add(x, y) == p : Nat}) -> Decimal.exact(n, m, p):
  %hm : Decimal.exact(n, _, p)
  %hp : Decimal.exact(n, None{}, _)
  N.le_trans(L.pow2(n), x, Nat.add(x, y), a, N.le_add_right(x, y))

def transport(+n: Nat, +m: Maybe<&2, Word(n)>, +a: Nat, +b: Nat, e: {a == b : Nat}, h: Decimal.exact(n, m, a)) -> Decimal.exact(n, m, b):
  %e : Decimal.exact(n, m, _)
  h

def charged(+m: Maybe<&2, Word(256n)>, +discount: Maybe<&2, Word(256n)>, +tail: Maybe<&2, Word(256n)>, +x: Nat, +y: Nat,
  +a: Decimal.exact(256n, m, x), +b: Decimal.exact(256n, tail, y)) ->
  Decimal.exact(256n, D.charge(m, discount, tail), Nat.add(bill(m, discount, x), y)):
  match m:
    case None{}: failed(256n, x, y, D.charge(None{}, discount, tail), Nat.add(bill(None{}, discount, x), y), a, {==}, {==})
    case Some{+w}:
      +d = D.delta(w, discount)
      +eq = Equal.trans(Nat, W.value(d), Nat.sub(W.value(w), amount(discount)), Nat.sub(x, amount(discount)), delta(w, discount),
        Equal.cong(Nat, Nat, z => Nat.sub(z, amount(discount)), W.value(w), x, a))
      transport(256n, F.add(d, tail), Nat.add(W.value(d), y), Nat.add(Nat.sub(x, amount(discount)), y),
        Equal.cong(Nat, Nat, z => Nat.add(z, y), W.value(d), Nat.sub(x, amount(discount)), eq), W.add(d, tail, y, b))

def used(+xs: D.Entries, +id: String, +now: Nat) -> Decimal.exact(256n, D.used(xs, id, now), total(xs, id, now)):
  match xs:
    case Nil{}: L.word_zero_nat(256n)
    case +e <> +rest:
      charged(D.debit(e, id, now), D.credit(rest, e, id, now), D.used(rest, id, now), debit(e, id, now), total(rest, id, now),
        debit_exact(e, id, now), used(rest, id, now))

def Mask() -> Data:
  List<&2, Bool>

def take(bs: Mask) -> Bool:
  match bs:
    case Nil{}: False{}
    case b <> _: b

def drop(bs: Mask) -> Mask:
  match bs:
    case Nil{}: []
    case _ <> rest: rest

def pick(b: Bool, x: Nat, y: Nat) -> Nat:
  match b:
    case False{}: y
    case True{}: Nat.add(x, y)

def selected(xs: D.Entries, +bs: Mask, +id: String, +now: Nat) -> Nat:
  match xs:
    case Nil{}: 0n
    case e <> rest: pick(take(bs), debit(e, id, now), selected(rest, drop(bs), id, now))

def clear(xs: D.Entries, +bs: Mask, +e: D.Entry) -> Bool:
  match xs:
    case Nil{}: True{}
    case k <> rest: Bool.not(take(bs) && D.conflicts(k, e)) && clear(rest, drop(bs), e)

def independent(xs: D.Entries, +bs: Mask) -> Bool:
  match xs:
    case Nil{}: True{}
    case e <> +rest: (Bool.not(take(bs)) || clear(rest, drop(bs), e)) && independent(rest, drop(bs))

def yes(b: Bool) -> Data:
  {b == True{} : Bool}

def no(b: Bool) -> Data:
  {b == False{} : Bool}

def test(b: Bool) -> Data:
  match b:
    case False{}: Unit
    case True{}: Empty

def impossible(h: yes(False{})) -> Empty:
  %h : test(_)
  Unit{}

def empty(-T: Type, e: Empty) -> T:
  match e:

def absurd(-T: Type, h: yes(False{})) -> T:
  empty(T, impossible(h))

def left(+a: Bool, +b: Bool, h: yes(a && b)) -> yes(a):
  B.eq_true_of_and_left(a, b, h)

def right(+a: Bool, +b: Bool, h: yes(a && b)) -> yes(b):
  B.eq_true_of_and_right(a, b, h)

def both(+a: Bool, +b: Bool, h: yes(a), k: yes(b)) -> yes(a && b):
  %Equal.sym(Bool, a, True{}, h) : yes(_ && b)
  k

def neither(+a: Bool, +b: Bool, h: no(a), k: no(b)) -> no(a || b):
  %Equal.sym(Bool, a, False{}, h) : no(_ || b)
  k

def first(+a: Bool, +b: Bool, h: no(a || b)) -> no(a):
  match a:
    case False{}: {==}
    case True{}: h

def second(+a: Bool, +b: Bool, h: no(a || b)) -> no(b):
  match a:
    case False{}: h
    case True{}: absurd(no(b), Equal.sym(Bool, True{}, False{}, h))

def missing_step(+eq: Bool, +x: String, +p: String, +ys: D.Points, +tail: Bool, +e: {String.eq(x, p) == eq : Bool},
  +found: yes(eq || tail), +head: no(D.has(ys, x)), ih: yes(tail) -> no(D.has(ys, p))) -> no(D.has(ys, p)):
  match eq:
    case False{}: ih(found)
    case True{}:
      %S.eq_of_eq_true(x, p, e) : no(D.has(ys, _))
      head

def missing(+xs: D.Points, +ys: D.Points, +p: String, +apart: no(D.shares(xs, ys)), +found: yes(D.has(xs, p))) -> no(D.has(ys, p)):
  match xs:
    case Nil{}: absurd(no(D.has(ys, p)), found)
    case +x <> +rest:
      +tail = D.shares(rest, ys)
      +a = D.has(ys, x)
      missing_step(String.eq(x, p), x, p, ys, D.has(rest, p), {==}, found, first(a, tail, apart),
        h => missing(rest, ys, p, second(a, tail, apart), h))

def restrict(+xs: D.Points, +ys: D.Points, +zs: D.Points, +sub: yes(D.included(xs, ys)), +free: no(D.shares(ys, zs))) -> no(D.shares(xs, zs)):
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      +a = D.has(ys, x)
      +b = D.included(rest, ys)
      neither(D.has(zs, x), D.shares(rest, zs), missing(ys, zs, x, free, left(a, b, sub)),
        restrict(rest, ys, zs, right(a, b, sub), free))

def different(+eq: Bool, +x: String, +p: String, +ys: D.Points, +e: {String.eq(x, p) == eq : Bool},
  +found: yes(D.has(ys, x)), +absent: no(D.has(ys, p))) -> no(eq):
  match eq:
    case False{}: {==}
    case True{}:
      %absent : {True{} == _ : Bool}
      %S.eq_of_eq_true(x, p, e) : {True{} == D.has(ys, _) : Bool}
      Equal.sym(Bool, D.has(ys, x), True{}, found)

def exclude(+xs: D.Points, +ys: D.Points, +p: String, +sub: yes(D.included(xs, ys)), +absent: no(D.has(ys, p))) -> no(D.has(xs, p)):
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      +a = D.has(ys, x)
      +b = D.included(rest, ys)
      neither(String.eq(x, p), D.has(rest, p), different(String.eq(x, p), x, p, ys, {==}, left(a, b, sub), absent),
        exclude(rest, ys, p, right(a, b, sub), absent))

def narrow(+zs: D.Points, +xs: D.Points, +ys: D.Points, +sub: yes(D.included(xs, ys)), +free: no(D.shares(zs, ys))) -> no(D.shares(zs, xs)):
  match zs:
    case Nil{}: {==}
    case +z <> +rest:
      +a = D.has(ys, z)
      +b = D.shares(rest, ys)
      neither(D.has(xs, z), D.shares(rest, xs), exclude(xs, ys, z, sub, first(a, b, free)),
        narrow(rest, xs, ys, sub, second(a, b, free)))

def inside(+k: D.Entry, +e: D.Entry) -> Bool:
  String.eq(D.asset(k), D.asset(e)) && D.included(D.points(k), D.points(e))

def guard(+b: Bool, +a: Bool, +c: Bool, +ok: yes(Bool.not(b && a)), f: no(a) -> no(c)) -> yes(Bool.not(b && c)):
  match b a c:
    case False{} _ _: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: ok
    case True{} False{} False{}: {==}
    case True{} False{} True{}: Equal.sym(Bool, True{}, False{}, f({==}))

def keep(+selected: Bool, +asset: Bool, +a: Bool, +c: Bool, +ok: yes(Bool.not(selected && (asset && a))), f: no(a) -> no(c)) ->
  yes(Bool.not(selected && (asset && c))):
  match asset:
    case False{}: ok
    case True{}: guard(selected, a, c, ok, f)

def smaller(+k: D.Entry, +e: D.Entry, +z: D.Entry, +b: Bool, +sub: yes(inside(k, e)), +ok: yes(Bool.not(b && D.conflicts(z, e)))) ->
  yes(Bool.not(b && D.conflicts(z, k))):
  +same = String.eq(D.asset(k), D.asset(e))
  +inc = D.included(D.points(k), D.points(e))
  +eq = S.eq_of_eq_true(D.asset(k), D.asset(e), left(same, inc, sub))
  %Equal.sym(String, D.asset(k), D.asset(e), eq) : yes(Bool.not(b && (String.eq(D.asset(z), _) && D.shares(D.points(z), D.points(k)))))
  keep(b, String.eq(D.asset(z), D.asset(e)), D.shares(D.points(z), D.points(e)), D.shares(D.points(z), D.points(k)), ok,
    h => narrow(D.points(z), D.points(k), D.points(e), right(same, inc, sub), h))

def shrink(+xs: D.Entries, +bs: Mask, +k: D.Entry, +e: D.Entry, +sub: yes(inside(k, e)), +ok: yes(clear(xs, bs, e))) -> yes(clear(xs, bs, k)):
  match xs:
    case Nil{}: {==}
    case +z <> +rest:
      +a = Bool.not(take(bs) && D.conflicts(z, e))
      +b = clear(rest, drop(bs), e)
      both(Bool.not(take(bs) && D.conflicts(z, k)), clear(rest, drop(bs), k), smaller(k, e, z, take(bs), sub, left(a, b, ok)),
        shrink(rest, drop(bs), k, e, sub, right(a, b, ok)))

# Each newly selected row spends a subset of the candidate's inputs.
def grows(xs: D.Entries, +bs: Mask, +cs: Mask, +e: D.Entry) -> Bool:
  match xs:
    case Nil{}: True{}
    case k <> rest: (Bool.not(take(cs)) || take(bs) || inside(k, e)) && grows(rest, drop(bs), drop(cs), e)

def refl(+b: Bool, +a: Bool) -> yes(Bool.not(b) || b || a):
  match b:
    case False{}: {==}
    case True{}: {==}

def same(+xs: D.Entries, +bs: Mask, +e: D.Entry) -> yes(grows(xs, bs, bs, e)):
  match xs:
    case Nil{}: {==}
    case +k <> +rest:
      both(Bool.not(take(bs)) || take(bs) || inside(k, e), grows(rest, drop(bs), drop(bs), e), refl(take(bs), inside(k, e)), same(rest, drop(bs), e))

def additional(+a: Bool, +b: Bool, +k: D.Entry, +e: D.Entry, +z: D.Entry, +g: yes(Bool.not(b) || a || inside(k, e)),
  +old: yes(Bool.not(a && D.conflicts(k, z))), +free: yes(Bool.not(D.conflicts(e, z)))) -> yes(Bool.not(b && D.conflicts(k, z))):
  match a b:
    case False{} False{}: {==}
    case True{} False{}: {==}
    case True{} True{}: old
    case False{} True{}:
      +same = String.eq(D.asset(k), D.asset(e))
      +inc = D.included(D.points(k), D.points(e))
      +eq = S.eq_of_eq_true(D.asset(k), D.asset(e), left(same, inc, g))
      %Equal.sym(String, D.asset(k), D.asset(e), eq) : yes(Bool.not(String.eq(_, D.asset(z)) && D.shares(D.points(k), D.points(z))))
      keep(True{}, String.eq(D.asset(e), D.asset(z)), D.shares(D.points(e), D.points(z)), D.shares(D.points(k), D.points(z)), free,
        h => restrict(D.points(k), D.points(e), D.points(z), right(same, inc, g), h))

def preserve(+xs: D.Entries, +bs: Mask, +cs: Mask, +e: D.Entry, +z: D.Entry, +g: yes(grows(xs, bs, cs, e)),
  +old: yes(clear(xs, bs, z)), +free: yes(Bool.not(D.conflicts(e, z)))) -> yes(clear(xs, cs, z)):
  match xs:
    case Nil{}: {==}
    case +k <> +rest:
      +a = Bool.not(take(cs)) || take(bs) || inside(k, e)
      +b = grows(rest, drop(bs), drop(cs), e)
      +c = Bool.not(take(bs) && D.conflicts(k, z))
      +d = clear(rest, drop(bs), z)
      both(Bool.not(take(cs) && D.conflicts(k, z)), clear(rest, drop(cs), z),
        additional(take(bs), take(cs), k, e, z, left(a, b, g), left(c, d, old), free),
        preserve(rest, drop(bs), drop(cs), e, z, right(a, b, g), right(c, d, old), free))

def no_head(+p: String, +rest: D.Points, h: no(D.has(p <> rest, p))) -> Empty:
  impossible(Equal.sym(Bool, True{}, False{}, Equal.trans(Bool, True{}, String.eq(p, p), False{}, S.eq_refl_sym(p), first(String.eq(p, p), D.has(rest, p), h))))

def flip_head(+b: Bool, +xs: D.Points, +p: String, +rest: D.Points, +eq: {D.has(xs, p) == b : Bool}, +free: no(D.shares(xs, p <> rest))) -> no(b):
  match b:
    case False{}: {==}
    case True{}: empty(no(True{}), no_head(p, rest, missing(xs, p <> rest, p, free, eq)))

def omit(+xs: D.Points, +p: String, +rest: D.Points, +free: no(D.shares(xs, p <> rest))) -> no(D.shares(xs, rest)):
  match xs:
    case Nil{}: {==}
    case +x <> +tail:
      +a = D.has(p <> rest, x)
      +b = D.shares(tail, p <> rest)
      neither(D.has(rest, x), D.shares(tail, rest), second(String.eq(p, x), D.has(rest, x), first(a, b, free)),
        omit(tail, p, rest, second(a, b, free)))

def flip_points(+xs: D.Points, +ys: D.Points, +free: no(D.shares(xs, ys))) -> no(D.shares(ys, xs)):
  match ys:
    case Nil{}: {==}
    case +p <> +rest:
      neither(D.has(xs, p), D.shares(rest, xs), flip_head(D.has(xs, p), xs, p, rest, {==}, free),
        flip_points(xs, rest, omit(xs, p, rest, free)))

def clash(+b: Bool, +h: yes(b), +bad: yes(Bool.not(b))) -> yes(False{}):
  %h : yes(Bool.not(_))
  bad

def flip(+a: Bool, +b: Bool, +k: D.Entry, +e: D.Entry, +eq: {String.eq(D.asset(e), D.asset(k)) == a : Bool},
  +he: {D.shares(D.points(k), D.points(e)) == b : Bool}, +free: yes(Bool.not(D.conflicts(k, e)))) -> yes(Bool.not(a && D.shares(D.points(e), D.points(k)))):
  match a b:
    case False{} _ : {==}
    case True{} False{}:
      %Equal.sym(Bool, D.shares(D.points(e), D.points(k)), False{}, flip_points(D.points(k), D.points(e), he)) : yes(Bool.not(_))
      {==}
    case True{} True{}:
      +x = D.asset(k)
      +y = D.asset(e)
      +same = Equal.trans(Bool, String.eq(x, y), String.eq(x, x), True{},
        Equal.cong(String, Bool, z => String.eq(x, z), y, x, S.eq_of_eq_true(y, x, eq)), S.eq_refl(x))
      absurd(yes(Bool.not(D.shares(D.points(e), D.points(k)))), clash(D.conflicts(k, e), both(String.eq(x, y), D.shares(D.points(k), D.points(e)), same, he), free))

def Extra(+xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat, +n: Nat) -> Type:
  &cs:Mask -> yes(independent(xs, cs)) & yes(grows(xs, bs, cs, e)) & {selected(xs, cs, id, t) == Nat.add(n, selected(xs, bs, id, t)) : Nat}

def zero(+xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat, +ok: yes(independent(xs, bs))) -> Extra(xs, bs, e, id, t, 0n):
  (bs, ok, same(xs, bs, e), {==})

def move(+x: Nat, +n: Nat, +y: Nat) -> {Nat.add(x, Nat.add(n, y)) == Nat.add(n, Nat.add(x, y)) : Nat}:
  %N.add_assoc(n, x, y) : {Nat.add(x, Nat.add(n, y)) == _ : Nat}
  %N.add_comm(x, n) : {Nat.add(x, Nat.add(n, y)) == Nat.add(_, y) : Nat}
  Equal.sym(Nat, Nat.add(Nat.add(x, n), y), Nat.add(x, Nat.add(n, y)), N.add_assoc(x, n, y))

def lift(+b: Bool, +xs: D.Entries, +bs: Mask, +k: D.Entry, +e: D.Entry, +id: String, +t: Nat, +n: Nat,
  +ok: yes(Bool.not(b) || clear(xs, bs, k)), +free: yes(Bool.not(b && D.conflicts(k, e))),
  h: Extra(xs, bs, e, id, t, n)) -> Extra(k <> xs, b <> bs, e, id, t, n):
  match b:
    case False{}:
      (cs, safe, g, eq) = h
      (False{} <> cs, safe, g, eq)
    case True{}:
      (+cs, safe, +g, eq) = h
      +f = flip(String.eq(D.asset(e), D.asset(k)), D.shares(D.points(k), D.points(e)), k, e, {==}, {==}, free)
      +x = debit(k, id, t)
      +a = selected(xs, cs, id, t)
      +y = selected(xs, bs, id, t)
      (True{} <> cs, both(clear(xs, cs, k), independent(xs, cs), preserve(xs, bs, cs, e, k, g, ok, f), safe), g,
        Equal.trans(Nat, Nat.add(x, a), Nat.add(x, Nat.add(n, y)), Nat.add(n, Nat.add(x, y)),
          Equal.cong(Nat, Nat, z => Nat.add(x, z), a, Nat.add(n, y), eq), move(x, n, y)))

def insert(+b: Bool, +xs: D.Entries, +bs: Mask, +k: D.Entry, +e: D.Entry, +id: String, +t: Nat,
  +ok: yes(independent(xs, bs)), +free: yes(Bool.not(b && D.conflicts(k, e))), +tail: yes(clear(xs, bs, e)),
  +hit: yes(D.conflicts(k, e)), +sub: yes(inside(k, e))) -> Extra(k <> xs, b <> bs, e, id, t, debit(k, id, t)):
  match b:
    case True{}: absurd(Extra(k <> xs, True{} <> bs, e, id, t, debit(k, id, t)), clash(D.conflicts(k, e), hit, free))
    case False{}:
      (True{} <> bs, both(clear(xs, bs, k), independent(xs, bs), shrink(xs, bs, k, e, sub, tail), ok),
        both(inside(k, e), grows(xs, bs, bs, e), sub, same(xs, bs, e)), {==})

def best(+b: Bool, +x: Word(256n), +y: Word(256n), +xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat,
  a: Extra(xs, bs, e, id, t, W.value(x)), h: Extra(xs, bs, e, id, t, W.value(y))) ->
  Extra(xs, bs, e, id, t, W.value(Bool.pick(Word(256n), b, y, x))):
  match b:
    case False{}: a
    case True{}: h

def maximum(+m: Maybe<&2, Word(256n)>, +tail: Maybe<&2, Word(256n)>, +xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat,
  +ok: yes(independent(xs, bs)), +x: Nat, +exact: Decimal.exact(256n, m, x),
  a: Extra(xs, bs, e, id, t, x), h: Extra(xs, bs, e, id, t, amount(tail))) -> Extra(xs, bs, e, id, t, amount(D.higher(m, tail))):
  match m tail:
    case None{} _: zero(xs, bs, e, id, t, ok)
    case Some{_} None{}: zero(xs, bs, e, id, t, ok)
    case Some{+w} Some{+y}:
      best(Cmp.is_le(Word.cmp(256n, w, y)), w, y, xs, bs, e, id, t,
        (%Equal.sym(Nat, W.value(w), x, exact) : Extra(xs, bs, e, id, t, _)
         a), h)

def extend(+hit: Bool, +sub: Bool, +xs: D.Entries, +bs: Mask, +k: D.Entry, +e: D.Entry, +id: String, +t: Nat,
  +ok: yes(independent(k <> xs, bs)), +free: yes(clear(k <> xs, bs, e)),
  +he: {Bool.and(D.live(k, t), D.conflicts(k, e)) == hit : Bool}, +inc: {D.included(D.points(k), D.points(e)) == sub : Bool},
  h: Extra(k <> xs, bs, e, id, t, amount(D.prior(xs, e, id, t)))) ->
  Extra(k <> xs, bs, e, id, t, amount(D.consider(hit, sub, _ => D.debit(k, id, t), _ => D.prior(xs, e, id, t)))):
  match hit sub:
    case False{} _: h
    case True{} False{}: zero(k <> xs, bs, e, id, t, ok)
    case True{} True{}:
      +b = take(bs)
      +rest = drop(bs)
      +a = Bool.not(b && D.conflicts(k, e))
      +c = clear(xs, rest, e)
      +conflict = right(D.live(k, t), D.conflicts(k, e), he)
      +same = String.eq(D.asset(k), D.asset(e))
      +all = both(same, D.included(D.points(k), D.points(e)), left(same, D.shares(D.points(k), D.points(e)), conflict), inc)
      maximum(D.debit(k, id, t), D.prior(xs, e, id, t), k <> xs, bs, e, id, t, ok, debit(k, id, t), debit_exact(k, id, t),
        insert(b, xs, rest, k, e, id, t, right(Bool.not(b) || clear(xs, rest, k), independent(xs, rest), ok),
          left(a, c, free), right(a, c, free), conflict, all), h)

def augment(+xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat, +ok: yes(independent(xs, bs)), +free: yes(clear(xs, bs, e))) ->
  Extra(xs, bs, e, id, t, amount(D.prior(xs, e, id, t))):
  match xs:
    case Nil{}:
      %Equal.sym(Nat, W.value(Word.zero(256n)), 0n, L.word_zero_nat(256n)) : Extra([], bs, e, id, t, _)
      zero([], bs, e, id, t, ok)
    case +k <> +rest:
      +b = take(bs)
      +cs = drop(bs)
      +a = Bool.not(b) || clear(rest, cs, k)
      +c = independent(rest, cs)
      +f = Bool.not(b && D.conflicts(k, e))
      +g = clear(rest, cs, e)
      extend(D.live(k, t) && D.conflicts(k, e), D.included(D.points(k), D.points(e)), rest, bs, k, e, id, t, ok, free, {==}, {==},
        lift(b, rest, cs, k, e, id, t, amount(D.prior(rest, e, id, t)), left(a, c, ok), left(f, g, free),
          augment(rest, cs, e, id, t, right(a, c, ok), right(f, g, free))))

def grant(+skip: Bool, +xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat, +ok: yes(independent(xs, bs)), +free: yes(clear(xs, bs, e))) ->
  Extra(xs, bs, e, id, t, amount(Bool.pick(Unit -> Maybe<&2, Word(256n)>, skip, _ => None{}, _ => D.prior(xs, e, id, t))(Unit{}))):
  match skip:
    case True{}: zero(xs, bs, e, id, t, ok)
    case False{}: augment(xs, bs, e, id, t, ok, free)

def covers(+x: Nat, +n: Nat) -> N.le(x, Nat.add(Nat.sub(x, n), n)):
  match x n:
    case 0n +b: N.zero_le(b)
    case 1n+ +a 0n:
      %N.add_zero_sym(1n+a) : N.le(1n+a, _)
      N.le_refl(1n+a)
    case 1n+ +a 1n+ +b:
      %Equal.sym(Nat, Nat.add(Nat.sub(a, b), 1n+b), 1n+Nat.add(Nat.sub(a, b), b), N.add_succ(Nat.sub(a, b), b)) : N.le(1n+a, _)
      covers(a, b)

def enough(+m: Maybe<&2, Word(256n)>, +d: Maybe<&2, Word(256n)>, +x: Nat) -> N.le(x, Nat.add(bill(m, d, x), amount(d))):
  match m:
    case None{}: N.le_add_right(x, amount(d))
    case Some{_}: covers(x, amount(d))

def combine(+x: Nat, +y: Nat, +n: Nat, +z: Nat, +w: Nat, +ok: N.le(x, Nat.add(z, n)), +h: N.le(Nat.add(n, y), w)) ->
  N.le(Nat.add(x, y), Nat.add(z, w)):
  N.le_trans(Nat.add(x, y), Nat.add(Nat.add(z, n), y), Nat.add(z, w), N.add_le_add_right(x, Nat.add(z, n), y, ok),
    (%Equal.sym(Nat, Nat.add(Nat.add(z, n), y), Nat.add(z, Nat.add(n, y)), N.add_assoc(z, n, y)) : N.le(_, Nat.add(z, w))
     N.add_le_add_left(Nat.add(n, y), w, z, h)))

def spend(+xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat, +n: Nat,
  proof: Extra(xs, bs, e, id, t, n), ih: @+cs:Mask -> yes(independent(xs, cs)) -> N.le(selected(xs, cs, id, t), total(xs, id, t))) -> N.le(Nat.add(n, selected(xs, bs, id, t)), total(xs, id, t)):
  (+cs, safe, _, eq) = proof
  %eq : N.le(_, total(xs, id, t))
  ih(cs, safe)

def bound(+b: Bool, +xs: D.Entries, +bs: Mask, +e: D.Entry, +id: String, +t: Nat,
  +ok: yes((Bool.not(b) || clear(xs, bs, e)) && independent(xs, bs)),
  ih: @+cs:Mask -> yes(independent(xs, cs)) -> N.le(selected(xs, cs, id, t), total(xs, id, t))) ->
  N.le(pick(b, debit(e, id, t), selected(xs, bs, id, t)), total(e <> xs, id, t)):
  match b:
    case False{}:
      +w = total(xs, id, t)
      N.le_trans(selected(xs, bs, id, t), w, Nat.add(cost(e, xs, id, t), w), ih(bs, ok), N.le_add_left(w, cost(e, xs, id, t)))
    case True{}:
      +a = clear(xs, bs, e)
      +r = independent(xs, bs)
      +skip = List.is_empty(&2, String, D.points(e)) || Bool.not(D.live(e, t))
      +d = D.credit(xs, e, id, t)
      +x = debit(e, id, t)
      +w = total(xs, id, t)
      combine(x, selected(xs, bs, id, t), amount(d), cost(e, xs, id, t), w, enough(D.debit(e, id, t), d, x),
        spend(xs, bs, e, id, t, amount(d), grant(skip, xs, bs, e, id, t, right(a, r, ok), left(a, r, ok)), ih))

def sound(+xs: D.Entries, +bs: Mask, +id: String, +t: Nat, +ok: yes(independent(xs, bs))) ->
  N.le(selected(xs, bs, id, t), total(xs, id, t)):
  match xs:
    case Nil{}: N.le_refl(0n)
    case +e <> +rest:
      bound(take(bs), rest, drop(bs), e, id, t, ok, +cs => h => sound(rest, cs, id, t, h))

def within(+xs: D.Entries, +bs: Mask, +id: String, +t: Nat, +w: Word(256n), +ok: yes(independent(xs, bs)),
  +got: {D.used(xs, id, t) == Some{w} : Maybe<&2, Word(256n)>}) -> N.le(selected(xs, bs, id, t), W.value(w)):
  +eq : {W.value(w) == total(xs, id, t) : Nat} = (%got : Decimal.exact(256n, _, total(xs, id, t))
    used(xs, id, t))
  %Equal.sym(Nat, W.value(w), total(xs, id, t), eq) : N.le(selected(xs, bs, id, t), _)
  sound(xs, bs, id, t, ok)

def all_rows(xs: D.Entries) -> Mask:
  match xs:
    case Nil{}: []
    case _ <> rest: True{} <> all_rows(rest)

def plain(xs: D.Entries) -> Bool:
  match xs:
    case Nil{}: True{}
    case e <> rest: List.is_empty(&2, String, D.points(e)) && plain(rest)

def full(+m: Maybe<&2, Word(256n)>, +x: Nat) -> {bill(m, None{}, x) == x : Nat}:
  match m:
    case None{}: {==}
    case Some{_}: N.sub_zero(x)

def plain_cost(+e: D.Entry, +xs: D.Entries, +id: String, +t: Nat, +empty: yes(List.is_empty(&2, String, D.points(e)))) ->
  {cost(e, xs, id, t) == debit(e, id, t) : Nat}:
  +x = debit(e, id, t)
  +m = D.debit(e, id, t)
  %Equal.sym(Bool, List.is_empty(&2, String, D.points(e)), True{}, empty) :
    {bill(m, Bool.pick(Unit -> Maybe<&2, Word(256n)>, _ || Bool.not(D.live(e, t)), u => None{}, u => D.prior(xs, e, id, t))(Unit{}), x) == x : Nat}
  full(m, x)

def plain_total(+xs: D.Entries, +id: String, +t: Nat, +ok: yes(plain(xs))) -> {total(xs, id, t) == selected(xs, all_rows(xs), id, t) : Nat}:
  match xs:
    case Nil{}: {==}
    case +e <> +rest:
      +a = List.is_empty(&2, String, D.points(e))
      +b = plain(rest)
      +x = cost(e, rest, id, t)
      %plain_cost(e, rest, id, t, left(a, b, ok)) : {Nat.add(x, total(rest, id, t)) == Nat.add(_, selected(rest, all_rows(rest), id, t)) : Nat}
      %plain_total(rest, id, t, right(a, b, ok)) : {Nat.add(x, total(rest, id, t)) == Nat.add(x, _) : Nat}
      {==}

law no_outpoints_unchanged:
  for +xs: D.Entries
  for +id: String
  for +t: Nat
  for +ok: yes(plain(xs))
  Decimal.exact(256n, D.used(xs, id, t), selected(xs, all_rows(xs), id, t))

def no_outpoints_unchanged(xs, id, t, ok):
  %plain_total(xs, id, t, ok) : Decimal.exact(256n, D.used(xs, id, t), _)
  used(xs, id, t)

def hit(+k: D.Entry, e: D.Entry, t: Nat) -> Bool:
  D.live(k, t) && D.conflicts(k, e)

def eligible(xs: D.Entries, +e: D.Entry, +id: String, +t: Nat) -> Bool:
  match xs:
    case Nil{}: True{}
    case +k <> rest:
      (Bool.not(hit(k, e, t)) || (D.included(D.points(k), D.points(e)) && Maybe.is_some(&2, Word(256n), D.debit(k, id, t)))) && eligible(rest, e, id, t)

def larger(+x: Nat, +y: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_le(x, y), y, x)

def peak(xs: D.Entries, +e: D.Entry, +id: String, +t: Nat) -> Nat:
  match xs:
    case Nil{}: 0n
    case +k <> +rest:
      +tail = peak(rest, e, id, t)
      Bool.pick(Nat, hit(k, e, t), larger(debit(k, id, t), tail), tail)

def represents(m: Maybe<&2, Word(256n)>, +n: Nat) -> Data:
  match m:
    case None{}: Empty
    case Some{w}: {W.value(w) == n : Nat}

def choose_max(+b: Bool, +x: Word(256n), +y: Word(256n)) ->
  {W.value(Bool.pick(Word(256n), b, y, x)) == Bool.pick(Nat, b, W.value(y), W.value(x)) : Nat}:
  match b:
    case False{}: {==}
    case True{}: {==}

def max_exact(+m: Maybe<&2, Word(256n)>, +tail: Maybe<&2, Word(256n)>, +x: Nat, +y: Nat,
  +has: yes(Maybe.is_some(&2, Word(256n), m)), +a: Decimal.exact(256n, m, x), +b: represents(tail, y)) -> represents(D.higher(m, tail), larger(x, y)):
  match m tail:
    case None{} _: impossible(has)
    case Some{_} None{}: b
    case Some{+w} Some{+z}:
      +cmp = Cmp.is_le(Word.cmp(256n, w, z))
      +u = W.value(Bool.pick(Word(256n), cmp, z, w))
      %a : {u == larger(_, y) : Nat}
      %b : {u == larger(W.value(w), _) : Nat}
      %L.word_cmp_nat(256n, w, z) : {u == Bool.pick(Nat, Cmp.is_le(_), W.value(z), W.value(w)) : Nat}
      choose_max(cmp, w, z)

def max_step(+b: Bool, +sub: Bool, +m: Maybe<&2, Word(256n)>, +tail: Maybe<&2, Word(256n)>, +x: Nat, +y: Nat,
  +ok: yes(Bool.not(b) || (sub && Maybe.is_some(&2, Word(256n), m))), +a: Decimal.exact(256n, m, x), +h: represents(tail, y)) ->
  represents(D.consider(b, sub, _ => m, _ => tail), Bool.pick(Nat, b, larger(x, y), y)):
  match b sub:
    case False{} _: h
    case True{} False{}: impossible(ok)
    case True{} True{}: max_exact(m, tail, x, y, ok, a, h)

def peak_exact(+xs: D.Entries, +e: D.Entry, +id: String, +t: Nat, +ok: yes(eligible(xs, e, id, t))) ->
  represents(D.prior(xs, e, id, t), peak(xs, e, id, t)):
  match xs:
    case Nil{}: L.word_zero_nat(256n)
    case +k <> +rest:
      +sub = D.included(D.points(k), D.points(e))
      +m = D.debit(k, id, t)
      +a = Bool.not(hit(k, e, t)) || (sub && Maybe.is_some(&2, Word(256n), m))
      +b = eligible(rest, e, id, t)
      max_step(hit(k, e, t), sub, m, D.prior(rest, e, id, t), debit(k, id, t), peak(rest, e, id, t),
        left(a, b, ok), debit_exact(k, id, t), peak_exact(rest, e, id, t, right(a, b, ok)))

def image(+m: Maybe<&2, Word(256n)>, +x: Nat, +h: represents(m, x)) -> {amount(m) == x : Nat}:
  match m:
    case None{}: empty({0n == x : Nat}, h)
    case Some{_}: h

def discount(+xs: D.Entries, +e: D.Entry, +id: String, +t: Nat, +ok: yes(eligible(xs, e, id, t)),
  +nonempty: no(List.is_empty(&2, String, D.points(e))), +live: yes(D.live(e, t))) -> {amount(D.credit(xs, e, id, t)) == peak(xs, e, id, t) : Nat}:
  +p = peak(xs, e, id, t)
  +m = D.prior(xs, e, id, t)
  %Equal.sym(Bool, List.is_empty(&2, String, D.points(e)), False{}, nonempty) :
    {amount(Bool.pick(Unit -> Maybe<&2, Word(256n)>, _ || Bool.not(D.live(e, t)), u => None{}, u => m)(Unit{})) == p : Nat}
  %Equal.sym(Bool, D.live(e, t), True{}, live) :
    {amount(Bool.pick(Unit -> Maybe<&2, Word(256n)>, Bool.not(_), u => None{}, u => m)(Unit{})) == p : Nat}
  image(m, p, peak_exact(xs, e, id, t, ok))

law replacement_delta:
  for +xs: D.Entries
  for +e: D.Entry
  for +id: String
  for +t: Nat
  for +nonempty: no(List.is_empty(&2, String, D.points(e)))
  for +live: yes(D.live(e, t))
  for +ok: yes(eligible(xs, e, id, t))
  for +w: Word(256n)
  for +fit: {D.debit(e, id, t) == Some{w} : Maybe<&2, Word(256n)>}
  Decimal.exact(256n, D.used(e <> xs, id, t), Nat.add(Nat.sub(debit(e, id, t), peak(xs, e, id, t)), total(xs, id, t)))

def replacement_delta(xs, e, id, t, nonempty, live, ok, w, fit):
  +m = D.used(e <> xs, id, t)
  +x = debit(e, id, t)
  +d = D.credit(xs, e, id, t)
  +y = total(xs, id, t)
  %discount(xs, e, id, t, ok, nonempty, live) : Decimal.exact(256n, m, Nat.add(Nat.sub(x, _), y))
  %fit : Decimal.exact(256n, m, Nat.add(bill(_, d, x), y))
  used(e <> xs, id, t)

