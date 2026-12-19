import Base
import ./multi.bend as M
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def Keys() -> Data:
  List<&2, M.Octets>

def split(+c: Bool, -A: Type, yes: {c == True{} : Bool} -> A, no: {c == False{} : Bool} -> A) -> A:
  match c:
    case True{}:
      yes({==})
    case False{}:
      no({==})

def impossible(-A: Type, h: {False{} == True{} : Bool}) -> A:
  Empty.absurd(A, B.false_ne_true()(h))

def lt(a: M.Octets, b: M.Octets) -> Data:
  {Bip.lt.be(a, b) == True{} : Bool}

def ge(a: M.Octets, b: M.Octets) -> Data:
  {Bip.lt.be(a, b) == False{} : Bool}

def same_head(+x: Nat, +xs: M.Octets, +y: Nat, +ys: M.Octets, eq: {Nat.is_eq(x, y) == True{} : Bool}) -> {Bip.lt.be(x <> xs, y <> ys) == Bip.lt.be(xs, ys) : Bool}:
  %Equal.sym(Bool, Nat.is_eq(x, y), True{}, eq) : {Bool.pick(Bool, _, Bip.lt.be(xs, ys), Nat.is_lt(x, y)) == Bip.lt.be(xs, ys) : Bool}
  {==}

def diff_head(+x: Nat, +xs: M.Octets, +y: Nat, +ys: M.Octets, ne: {Nat.is_eq(x, y) == False{} : Bool}) -> {Bip.lt.be(x <> xs, y <> ys) == Nat.is_lt(x, y) : Bool}:
  %Equal.sym(Bool, Nat.is_eq(x, y), False{}, ne) : {Bool.pick(Bool, _, Bip.lt.be(xs, ys), Nat.is_lt(x, y)) == Nat.is_lt(x, y) : Bool}
  {==}

def strict(+x: Nat, +xs: M.Octets, +y: Nat, +ys: M.Octets, +h: N.lt(x, y)) -> lt(x <> xs, y <> ys):
  split(Nat.is_eq(x, y), lt(x <> xs, y <> ys),
    eq => Empty.absurd(lt(x <> xs, y <> ys), N.lt_irrefl(x)((%Equal.sym(Nat, x, y, N.eq_of_is_eq(x, y, eq)) : N.lt(x, _); h))),
    ne => (%Equal.sym(Bool, Bip.lt.be(x <> xs, y <> ys), Nat.is_lt(x, y), diff_head(x, xs, y, ys, ne)) : {_ == True{} : Bool}; h))

def less_head(+x: Nat, +xs: M.Octets, +y: Nat, +ys: M.Octets, +h: lt(x <> xs, y <> ys), -A: Type, same: {x == y : Nat} -> lt(xs, ys) -> A, less: N.lt(x, y) -> A) -> A:
  split(Nat.is_eq(x, y), A,
    +eq => same(N.eq_of_is_eq(x, y, eq), Equal.trans(Bool, Bip.lt.be(xs, ys), Bip.lt.be(x <> xs, y <> ys), True{}, Equal.sym(Bool, Bip.lt.be(x <> xs, y <> ys), Bip.lt.be(xs, ys), same_head(x, xs, y, ys, eq)), h)),
    ne => less(Equal.trans(Bool, Nat.is_lt(x, y), Bip.lt.be(x <> xs, y <> ys), True{}, Equal.sym(Bool, Bip.lt.be(x <> xs, y <> ys), Nat.is_lt(x, y), diff_head(x, xs, y, ys, ne)), h)))

def trans(+a: M.Octets, +b: M.Octets, +c: M.Octets, +ab: lt(a, b), +bc: lt(b, c)) -> lt(a, c):
  match a b c:
    case Nil{} _ _:
      impossible(lt([], c), ab)
    case Con{+x, +xs} Nil{} _:
      impossible(lt(x <> xs, c), ab)
    case Con{+x, +xs} Con{+y, +ys} Nil{}:
      impossible(lt(x <> xs, []), bc)
    case Con{+x, +xs} Con{+y, +ys} Con{+z, +zs}:
      less_head(x, xs, y, ys, ab, lt(x <> xs, z <> zs),
        +xy => +s => less_head(y, ys, z, zs, bc, lt(x <> xs, z <> zs),
          yz => t => (%Equal.trans(Nat, x, y, z, xy, yz) : lt(x <> xs, _ <> zs); %N.is_eq_refl_sym(x) : {Bool.pick(Bool, _, Bip.lt.be(xs, zs), Nat.is_lt(x, x)) == True{} : Bool}; trans(xs, ys, zs, s, t)),
          h => strict(x, xs, z, zs, (%Equal.sym(Nat, x, y, xy) : N.lt(_, z); h))),
        +h => less_head(y, ys, z, zs, bc, lt(x <> xs, z <> zs),
          yz => t => strict(x, xs, z, zs, (%yz : N.lt(x, _); h)),
          i => strict(x, xs, z, zs, N.lt_trans(x, y, z, h, i))))

def irrefl(+a: M.Octets) -> ge(a, a):
  match a:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      Equal.trans(Bool, Bip.lt.be(x <> xs, x <> xs), Bip.lt.be(xs, xs), False{}, same_head(x, xs, x, xs, N.is_eq_refl(x)), irrefl(xs))

def asym(+a: M.Octets, +b: M.Octets, h: lt(a, b)) -> ge(b, a):
  split(Bip.lt.be(b, a), ge(b, a),
    g => impossible(ge(b, a), (%irrefl(a) : {_ == True{} : Bool}; trans(a, b, a, h, g))),
    g => g)

def front(+x: M.Octets, +y: M.Octets, +ys: Keys, h: lt(x, y)) -> {M.insert(x, y <> ys) == x <> y <> ys : Keys}:
  %Equal.sym(Bool, Bip.lt.be(x, y), True{}, h) : {Bool.pick(Keys, _, x <> y <> ys, y <> M.insert(x, ys)) == x <> y <> ys : Keys}
  {==}

def back(+x: M.Octets, +y: M.Octets, +ys: Keys, h: ge(x, y)) -> {M.insert(x, y <> ys) == y <> M.insert(x, ys) : Keys}:
  %Equal.sym(Bool, Bip.lt.be(x, y), False{}, h) : {Bool.pick(Keys, _, x <> y <> ys, y <> M.insert(x, ys)) == y <> M.insert(x, ys) : Keys}
  {==}

def before(x: M.Octets, ys: Keys) -> Type:
  match ys:
    case Nil{}:
      Unit
    case Con{y, _}:
      ge(y, x)

def ordered(keys: Keys) -> Type:
  match keys:
    case Nil{}:
      Unit
    case Con{x, +xs}:
      before(x, xs) & ordered(xs)

def still_before(+x: M.Octets, +y: M.Octets, +ys: Keys, h: ge(x, y), first: before(y, ys)) -> before(y, M.insert(x, ys)):
  match ys:
    case Nil{}:
      h
    case Con{+z, +zs}:
      split(Bip.lt.be(x, z), before(y, M.insert(x, z <> zs)),
        yes => (%Equal.sym(Keys, M.insert(x, z <> zs), x <> z <> zs, front(x, z, zs, yes)) : before(y, _); h),
        no => (%Equal.sym(Keys, M.insert(x, z <> zs), z <> M.insert(x, zs), back(x, z, zs, no)) : before(y, _); first))

def after(+x: M.Octets, +y: M.Octets, +ys: Keys, +h: ge(x, y), facts: before(y, ys) & ordered(ys), step: ordered(ys) -> ordered(M.insert(x, ys))) -> ordered(M.insert(x, y <> ys)):
  (first, rest) = facts
  %Equal.sym(Keys, M.insert(x, y <> ys), y <> M.insert(x, ys), back(x, y, ys, h)) : ordered(_)
  (still_before(x, y, ys, h, first), step(rest))

def insert_ordered(+x: M.Octets, +ys: Keys, facts: ordered(ys)) -> ordered(M.insert(x, ys)):
  match ys:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{+y, +rest}:
      split(Bip.lt.be(x, y), ordered(ys) -> ordered(M.insert(x, ys)),
        +h => ok => (%Equal.sym(Keys, M.insert(x, ys), x <> ys, front(x, y, rest, h)) : ordered(_); (asym(x, y, h), ok)),
        h => ok => after(x, y, rest, h, ok, tail => insert_ordered(x, rest, tail)))(facts)

law sorted_keys:
  for +keys: List<&2, List<&2, Nat>>
  ordered(M.sort(keys))

def sorted_keys(keys):
  match keys:
    case Nil{}:
      Unit{}
    case Con{+x, +xs}:
      insert_ordered(x, M.sort(xs), sorted_keys(xs))

def inc(b: Bool, +n: Nat) -> Nat:
  Bool.pick(Nat, b, 1n+n, n)

def commute_inc(+a: Bool, +b: Bool, +n: Nat) -> {inc(a, inc(b, n)) == inc(b, inc(a, n)) : Nat}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def count(+x: M.Octets, keys: Keys) -> Nat:
  match keys:
    case Nil{}:
      0n
    case Con{y, ys}:
      inc(P.same(x, y), count(x, ys))

def count_insert(+x: M.Octets, +y: M.Octets, +ys: Keys) -> {count(x, M.insert(y, ys)) == count(x, y <> ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+z, +zs}:
      split(Bip.lt.be(y, z), {count(x, M.insert(y, ys)) == count(x, y <> ys) : Nat},
        h => Equal.cong(Keys, Nat, ks => count(x, ks), M.insert(y, ys), y <> ys, front(y, z, zs, h)),
        h => (
          %Equal.sym(Keys, M.insert(y, ys), z <> M.insert(y, zs), back(y, z, zs, h)) : {count(x, _) == count(x, y <> ys) : Nat}
          %commute_inc(P.same(x, z), P.same(x, y), count(x, zs)) : {count(x, z <> M.insert(y, zs)) == _ : Nat}
          Equal.cong(Nat, Nat, n => inc(P.same(x, z), n), count(x, M.insert(y, zs)), count(x, y <> zs), count_insert(x, y, zs))))

law keeps_keys:
  for +x: M.Octets
  for +keys: Keys
  {count(x, M.sort(keys)) == count(x, keys) : Nat}

def keeps_keys(x, keys):
  match keys:
    case Nil{}:
      {==}
    case Con{+y, +ys}:
      %Equal.sym(Nat, count(x, M.insert(y, M.sort(ys))), count(x, y <> M.sort(ys)), count_insert(x, y, M.sort(ys))) : {_ == count(x, y <> ys) : Nat}
      Equal.cong(Nat, Nat, n => inc(P.same(x, y), n), count(x, M.sort(ys)), count(x, ys), keeps_keys(x, ys))

def head_ge(+x: Nat, +xs: M.Octets, +y: Nat, +ys: M.Octets, +h: ge(x <> xs, y <> ys)) -> N.le(y, x):
  split(Nat.is_eq(x, y), N.le(y, x),
    eq => (%N.eq_of_is_eq(x, y, eq) : N.le(_, x); N.le_refl(x)),
    ne => N.le_of_not_lt(x, y, (%diff_head(x, xs, y, ys, ne) : {_ == False{} : Bool}; h)))

def tail_ge(+x: Nat, +xs: M.Octets, +y: Nat, +ys: M.Octets, eq: {x == y : Nat}, h: ge(x <> xs, y <> ys)) -> ge(xs, ys):
  %same_head(x, xs, y, ys, (%eq : {Nat.is_eq(x, _) == True{} : Bool}; N.is_eq_refl(x))) : {_ == False{} : Bool}
  h

def len(xs: M.Octets) -> Nat:
  List.length(&2, Nat, xs)

def tied(+a: M.Octets, +b: M.Octets, size: {len(a) == len(b) : Nat}, +ab: ge(a, b), +ba: ge(b, a)) -> {a == b : M.Octets}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +ys}:
      Empty.absurd({[] == y <> ys : M.Octets}, N.zero_ne_succ(len(ys))(size))
    case Con{+x, +xs} Nil{}:
      Empty.absurd({x <> xs == [] : M.Octets}, N.succ_ne_zero(len(xs))(size))
    case Con{+x, +xs} Con{+y, +ys}:
      +eq = N.le_antisymm(x, y, head_ge(y, ys, x, xs, ba), head_ge(x, xs, y, ys, ab))
      %eq : {x <> xs == _ <> ys : M.Octets}
      %tied(xs, ys, N.succ_inj(len(xs), len(ys), size), tail_ge(x, xs, y, ys, eq, ab), tail_ge(y, ys, x, xs, Equal.sym(Nat, x, y, eq), ba)) : {x <> xs == x <> _ : M.Octets}
      {==}

def first_of_two(+x: M.Octets, +y: M.Octets, +z: M.Octets, +zs: Keys, xy: lt(x, y), xz: lt(x, z)) -> {M.insert(x, M.insert(y, z <> zs)) == x <> M.insert(y, z <> zs) : Keys}:
  split(Bip.lt.be(y, z), {M.insert(x, M.insert(y, z <> zs)) == x <> M.insert(y, z <> zs) : Keys},
    h => (%Equal.sym(Keys, M.insert(y, z <> zs), y <> z <> zs, front(y, z, zs, h)) : {M.insert(x, _) == x <> _ : Keys}; front(x, y, z <> zs, xy)),
    h => (%Equal.sym(Keys, M.insert(y, z <> zs), z <> M.insert(y, zs), back(y, z, zs, h)) : {M.insert(x, _) == x <> _ : Keys}; front(x, z, M.insert(y, zs), xz)))

def commute(+x: M.Octets, +y: M.Octets, +zs: Keys) -> Data:
  {M.insert(x, M.insert(y, zs)) == M.insert(y, M.insert(x, zs)) : Keys}

def both_after(+x: M.Octets, +y: M.Octets, +z: M.Octets, +zs: Keys, +xz: ge(x, z), +yz: ge(y, z), ih: commute(x, y, zs)) -> commute(x, y, z <> zs):
  %Equal.sym(Keys, M.insert(y, z <> zs), z <> M.insert(y, zs), back(y, z, zs, yz)) : {M.insert(x, _) == M.insert(y, M.insert(x, z <> zs)) : Keys}
  %Equal.sym(Keys, M.insert(x, z <> zs), z <> M.insert(x, zs), back(x, z, zs, xz)) : {M.insert(x, z <> M.insert(y, zs)) == M.insert(y, _) : Keys}
  %Equal.sym(Keys, M.insert(x, z <> M.insert(y, zs)), z <> M.insert(x, M.insert(y, zs)), back(x, z, M.insert(y, zs), xz)) : {_ == M.insert(y, z <> M.insert(x, zs)) : Keys}
  %Equal.sym(Keys, M.insert(y, z <> M.insert(x, zs)), z <> M.insert(y, M.insert(x, zs)), back(y, z, M.insert(x, zs), yz)) : {z <> M.insert(x, M.insert(y, zs)) == _ : Keys}
  %ih : {z <> M.insert(x, M.insert(y, zs)) == z <> _ : Keys}
  {==}

def commute_lt(+x: M.Octets, +y: M.Octets, +zs: Keys, +xy: lt(x, y)) -> commute(x, y, zs):
  match zs:
    case Nil{}:
      %Equal.sym(Keys, M.insert(x, [y]), [x, y], front(x, y, [], xy)) : {_ == M.insert(y, [x]) : Keys}
      Equal.sym(Keys, M.insert(y, [x]), [x, y], back(y, x, [], asym(x, y, xy)))
    case Con{+z, +rest}:
      split(Bip.lt.be(x, z), commute(x, y, zs),
        +xz => (
          %Equal.sym(Keys, M.insert(x, zs), x <> zs, front(x, z, rest, xz)) : {M.insert(x, M.insert(y, zs)) == M.insert(y, _) : Keys}
          Equal.trans(Keys, M.insert(x, M.insert(y, zs)), x <> M.insert(y, zs), M.insert(y, x <> zs), first_of_two(x, y, z, rest, xy, xz), Equal.sym(Keys, M.insert(y, x <> zs), x <> M.insert(y, zs), back(y, x, zs, asym(x, y, xy))))),
        +xz => split(Bip.lt.be(y, z), commute(x, y, zs),
          yz => impossible(commute(x, y, zs), (%xz : {_ == True{} : Bool}; trans(x, y, z, xy, yz))),
          yz => both_after(x, y, z, rest, xz, yz, commute_lt(x, y, rest, xy))))

def insert_swap(+x: M.Octets, +y: M.Octets, +zs: Keys, size: {len(x) == len(y) : Nat}) -> commute(x, y, zs):
  split(Bip.lt.be(x, y), commute(x, y, zs),
    xy => commute_lt(x, y, zs, xy),
    xy => split(Bip.lt.be(y, x), commute(x, y, zs),
      yx => Equal.sym(Keys, M.insert(y, M.insert(x, zs)), M.insert(x, M.insert(y, zs)), commute_lt(y, x, zs, yx)),
      yx => (%tied(x, y, size, xy, yx) : commute(x, _, zs); {==})))

def sort_prefix(+a: Keys, +b: Keys, +c: Keys, h: {M.sort(b) == M.sort(c) : Keys}) -> {M.sort(List.append(&2, M.Octets, a, b)) == M.sort(List.append(&2, M.Octets, a, c)) : Keys}:
  match a:
    case Nil{}:
      h
    case Con{+z, +zs}:
      %sort_prefix(zs, b, c, h) : {M.sort(List.append(&2, M.Octets, a, b)) == M.insert(z, _) : Keys}
      {==}

def size_prefix(+a: Keys, +b: Keys, +c: Keys, h: {List.length(&2, M.Octets, b) == List.length(&2, M.Octets, c) : Nat}) -> {List.length(&2, M.Octets, List.append(&2, M.Octets, a, b)) == List.length(&2, M.Octets, List.append(&2, M.Octets, a, c)) : Nat}:
  match a:
    case Nil{}:
      h
    case Con{+z, +zs}:
      %size_prefix(zs, b, c, h) : {List.length(&2, M.Octets, List.append(&2, M.Octets, a, b)) == 1n+_ : Nat}
      {==}

# Only the two keys that change places need the same length.
law order_free:
  for +k: Nat
  for +n: Nat
  for +a: Keys
  for +b: Keys
  for +x: M.Octets
  for +y: M.Octets
  for hx: {len(x) == n : Nat}
  for hy: {len(y) == n : Nat}
  {M.script(k, List.append(&2, M.Octets, a, x <> y <> b)) == M.script(k, List.append(&2, M.Octets, a, y <> x <> b)) : M.Octets}

def order_free(k, n, a, b, x, y, hx, hy):
  +left = {x <> y <> b : Keys}
  +right = {y <> x <> b : Keys}
  +keys = List.append(&2, M.Octets, a, left)
  size = Equal.trans(Nat, len(x), n, len(y), hx, Equal.sym(Nat, len(y), n, hy))
  %sort_prefix(a, left, right, insert_swap(x, y, M.sort(b), size)) :
    {M.script(k, keys) == Nat.add(80n, k) <> List.append(&2, Nat, M.pushes(_), [Nat.add(80n, List.length(&2, M.Octets, List.append(&2, M.Octets, a, right))), 174n]) : M.Octets}
  %size_prefix(a, left, right, {==}) :
    {M.script(k, keys) == Nat.add(80n, k) <> List.append(&2, Nat, M.pushes(M.sort(keys)), [Nat.add(80n, _), 174n]) : M.Octets}
  {==}
