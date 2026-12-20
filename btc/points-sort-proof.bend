import Base
import ./policy.bend as P
import ../spend/ledger.bend as L
import ../spend/independent-proof.bend as I
import bend-kit-lemmas@0.1.5.1/lemmas.bend as W
import bend-mathlib@0.8.0.0/bool.bend as B

def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}: GT{}
    case EQ{}: EQ{}
    case GT{}: LT{}

def reverse_nat(+a: Nat, +b: Nat) -> {Nat.cmp(b, a) == flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+x 1n+y: reverse_nat(x, y)

def reverse_u32(+a: U32, +b: U32) -> {U32.cmp(b, a) == flip(U32.cmp(a, b)) : Cmp}:
  %W.u32_cmp_nat_sym(b, a) : {_ == flip(U32.cmp(a, b)) : Cmp}
  %W.u32_cmp_nat_sym(a, b) : {Nat.cmp(U32.to_nat(b), U32.to_nat(a)) == flip(_) : Cmp}
  reverse_nat(U32.to_nat(a), U32.to_nat(b))

def reverse_order(+a: String, +b: String, +c: Cmp) -> {String.order.go(b, a, flip(c)) == flip(String.order.go(a, b, c)) : Cmp}:
  match a b c:
    case SCon{Chr{+x}, +s} SCon{Chr{+y}, +t} EQ{}:
      %Equal.sym(Cmp, U32.cmp(y, x), flip(U32.cmp(x, y)), reverse_u32(x, y)) : {String.order.go(t, s, _) == flip(String.order.go(s, t, U32.cmp(x, y))) : Cmp}
      reverse_order(s, t, U32.cmp(x, y))
    case SNil{} SNil{} EQ{}: {==}
    case SNil{} SCon{Chr{_}, _} EQ{}: {==}
    case SCon{Chr{_}, _} SNil{} EQ{}: {==}
    case SNil{} SNil{} LT{}: {==}
    case SNil{} SCon{Chr{_}, _} LT{}: {==}
    case SCon{Chr{_}, _} SNil{} LT{}: {==}
    case SCon{Chr{_}, _} SCon{Chr{_}, _} LT{}: {==}
    case SNil{} SNil{} GT{}: {==}
    case SNil{} SCon{Chr{_}, _} GT{}: {==}
    case SCon{Chr{_}, _} SNil{} GT{}: {==}
    case SCon{Chr{_}, _} SCon{Chr{_}, _} GT{}: {==}

def valid(x: String) -> Data:
  I.yes(L.outpoint(String.split(x, ':')))

def before(x: String, y: String) -> Data:
  I.yes(String.is_lt(x, y))

def ordered(xs: L.Points, prev: String) -> Data:
  I.yes(L.ordered(xs, prev))

def cons(+x: String, +xs: L.Points, +prev: String, lt: before(prev, x), ok: valid(x), rest: ordered(xs, x)) -> ordered(x <> xs, prev):
  +v = L.outpoint(String.split(x, ':'))
  I.both(String.is_lt(prev, x) && v, L.ordered(xs, x), I.both(String.is_lt(prev, x), v, lt, ok), rest)

def place(+c: Cmp, +x: String, +y: String, +ys: L.Points, +prev: String,
  eq: {String.order(x, y) == c : Cmp}, rev: {String.order(y, x) == flip(c) : Cmp},
  miss: I.no(Cmp.is_eq(flip(c)) || L.has(ys, x)), hx: before(prev, x), ok: valid(x), +h: ordered(y <> ys, prev),
  recur: I.no(L.has(ys, x)) -> before(y, x) -> ordered(ys, y) -> ordered(P.insert(x, ys), y)) ->
  ordered(Bool.pick(Unit -> L.Points, Cmp.is_le(c), _ => x <> y <> ys, _ => y <> P.insert(x, ys))(Unit{}), prev):
  match c:
    case EQ{}:
      Empty.absurd(ordered(x <> y <> ys, prev), B.true_ne_false()(miss))
    case LT{}:
      +v = L.outpoint(String.split(y, ':'))
      +head = I.left(String.is_lt(prev, y) && v, L.ordered(ys, y), h)
      cons(x, y <> ys, prev, hx, ok, cons(y, ys, x, Equal.cong(Cmp, Bool, Cmp.is_lt, String.order(x, y), LT{}, eq),
        I.right(String.is_lt(prev, y), v, head), I.right(String.is_lt(prev, y) && v, L.ordered(ys, y), h)))
    case GT{}:
      +v = L.outpoint(String.split(y, ':'))
      +head = I.left(String.is_lt(prev, y) && v, L.ordered(ys, y), h)
      cons(y, P.insert(x, ys), prev, I.left(String.is_lt(prev, y), v, head), I.right(String.is_lt(prev, y), v, head),
        recur(miss, Equal.cong(Cmp, Bool, Cmp.is_lt, String.order(y, x), LT{}, rev), I.right(String.is_lt(prev, y) && v, L.ordered(ys, y), h)))

def insert(+xs: L.Points, +x: String, +prev: String, +ok: valid(x), miss: I.no(L.has(xs, x)), hx: before(prev, x), h: ordered(xs, prev)) ->
  ordered(P.insert(x, xs), prev):
  match xs:
    case Nil{}: cons(x, [], prev, hx, ok, {==})
    case +y <> +ys:
      +rev = reverse_order(x, y, EQ{})
      place(String.order(x, y), x, y, ys, prev, {==}, rev,
        (%rev : I.no(Cmp.is_eq(_) || L.has(ys, x))
         miss), hx, ok, h, m => lt => tail => insert(ys, x, y, ok, m, lt, tail))

type Query is Data:
  Member{key: String}
  Shares{points: L.Points}
  Included{points: L.Points}

def query(q: Query, xs: L.Points) -> Bool:
  match q:
    case Member{p}: L.has(xs, p)
    case Shares{ps}: L.shares(xs, ps)
    case Included{ps}: L.included(xs, ps)

def lift(+q: Query, +x: String, +xs: L.Points, +ys: L.Points, h: {query(q, xs) == query(q, ys) : Bool}) ->
  {query(q, x <> xs) == query(q, x <> ys) : Bool}:
  match q:
    case Member{+p}: Equal.cong(Bool, Bool, v => String.eq(x, p) || v, L.has(xs, p), L.has(ys, p), h)
    case Shares{+ps}: Equal.cong(Bool, Bool, v => L.has(ps, x) || v, L.shares(xs, ps), L.shares(ys, ps), h)
    case Included{+ps}: Equal.cong(Bool, Bool, v => L.has(ps, x) && v, L.included(xs, ps), L.included(ys, ps), h)

def swap_or(+a: Bool, +b: Bool, +c: Bool) -> {a || (b || c) == b || (a || c) : Bool}:
  %B.or_assoc(a, b, c) : {_ == b || (a || c) : Bool}
  %B.or_comm(b, a) : {_ || c == b || (a || c) : Bool}
  B.or_assoc(b, a, c)

def swap_and(+a: Bool, +b: Bool, +c: Bool) -> {a && (b && c) == b && (a && c) : Bool}:
  %B.and_assoc(a, b, c) : {_ == b && (a && c) : Bool}
  %B.and_comm(b, a) : {_ && c == b && (a && c) : Bool}
  B.and_assoc(b, a, c)

def swap(+q: Query, +x: String, +y: String, +xs: L.Points) -> {query(q, x <> y <> xs) == query(q, y <> x <> xs) : Bool}:
  match q:
    case Member{+p}: swap_or(String.eq(x, p), String.eq(y, p), L.has(xs, p))
    case Shares{+ps}: swap_or(L.has(ps, x), L.has(ps, y), L.shares(xs, ps))
    case Included{+ps}: swap_and(L.has(ps, x), L.has(ps, y), L.included(xs, ps))

def branch(c: Bool, +q: Query, +x: String, +y: String, +ys: L.Points, ih: {query(q, P.insert(x, ys)) == query(q, x <> ys) : Bool}) ->
  {query(q, Bool.pick(Unit -> L.Points, c, _ => x <> y <> ys, _ => y <> P.insert(x, ys))(Unit{})) == query(q, x <> y <> ys) : Bool}:
  match c:
    case True{}: {==}
    case False{}:
      Equal.trans(Bool, query(q, y <> P.insert(x, ys)), query(q, y <> x <> ys), query(q, x <> y <> ys),
        lift(q, y, P.insert(x, ys), x <> ys, ih), swap(q, y, x, ys))

def inserted(+xs: L.Points, +q: Query, +x: String) -> {query(q, P.insert(x, xs)) == query(q, x <> xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case +y <> +ys: branch(String.is_le(x, y), q, x, y, ys, inserted(ys, q, x))

def preserved(+xs: L.Points, +q: Query) -> {query(q, P.sort(xs)) == query(q, xs) : Bool}:
  match xs:
    case Nil{}: {==}
    case +x <> +ys:
      Equal.trans(Bool, query(q, P.sort(x <> ys)), query(q, x <> P.sort(ys)), query(q, x <> ys),
        inserted(P.sort(ys), q, x), lift(q, x, P.sort(ys), ys, preserved(ys, q)))
