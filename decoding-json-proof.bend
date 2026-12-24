import Base
import ./decoding-json.bend as J
import ./decoding-proof.bend as P
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B

def Fields() -> Data:
  List<&2, J.SpotField>

def Checked(xs: Fields) -> Type:
  {J.valid(xs) == True{} : Bool}

def guard_checked(+xs: Fields, +ok: Bool, h: {J.valid(xs) == ok : Bool}) -> P.OnSome(Fields, J.guard(ok, xs), Checked):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      h

def checked(+m: Maybe<&2, Fields>) -> P.OnSome(Fields, J.checked(m), Checked):
  match m:
    case None{}:
      Unit{}
    case Some{+xs}:
      guard_checked(xs, J.valid(xs), {==})

def parsed_if(ok: Bool, +s: String) -> P.OnSome(Fields, J.parse_if(ok, s), Checked):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      checked(J.object(Json.parse.strict.bytes(Bytes.from_string(s), 1)))

def accepted_checked(+s: String, +xs: Fields, e: {J.parse(s) == Some{xs} : Maybe<&2, Fields>}) -> Checked(xs):
  P.evidence(Fields, Checked, J.parse(s), xs, e, parsed_if(Bool.and(Nat.is_le(String.length(s), 4096n), J.framed(J.suffix(s, J.Outside{}))), s))

# A field occurrence is a position and structural equality, independent of lookup.
def At(xs: Fields, i: Nat, name: String, value: String) -> Type:
  match xs i:
    case Nil{} _:
      Empty
    case J.Field{k, v} <> _ 0n:
      {k == name : String} & {v == value : String}
    case J.Field{_, _} <> tail 1n+p:
      At(tail, p, name, value)

def head_agrees(+k: String, +v: String, +tail: Fields, +name: String, +value: String, h: {k == name : String} & {v == value : String}) -> {J.lookup(J.Field{k, v} <> tail, name) == Some{value} : Maybe<&2, String>}:
  (key, val) = h
  %key : {J.lookup(J.Field{k, v} <> tail, _) == Some{value} : Maybe<&2, String>}
  %val : {J.lookup(J.Field{k, v} <> tail, k) == Some{_} : Maybe<&2, String>}
  %Equal.sym(Bool, String.eq(k, k), True{}, S.eq_refl(k)) : {Bool.pick(Maybe<&2, String>, _, Some{v}, J.lookup(tail, k)) == Some{v} : Maybe<&2, String>}
  {==}

def tail_clash(+k: String, +tail: Fields, +name: String, +value: String, ek: {k == name : String}, fresh: {Bool.not(J.present(J.lookup(tail, k))) == True{} : Bool}, hit: {J.lookup(tail, name) == Some{value} : Maybe<&2, String>}) -> Empty:
  bad : {Bool.not(J.present(J.lookup(tail, name))) == True{} : Bool} = (%ek : {Bool.not(J.present(J.lookup(tail, _))) == True{} : Bool}; fresh)
  contradiction : {False{} == True{} : Bool} = (%hit : {Bool.not(J.present(_)) == True{} : Bool}; bad)
  B.false_ne_true()(contradiction)

def no_conflict(+k: String, +tail: Fields, +name: String, +value: String, +same: Bool, e: {String.eq(k, name) == same : Bool}, fresh: {Bool.not(J.present(J.lookup(tail, k))) == True{} : Bool}, hit: {J.lookup(tail, name) == Some{value} : Maybe<&2, String>}) -> {same == False{} : Bool}:
  match same:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, tail_clash(k, tail, name, value, S.eq_of_eq_true(k, name, e), fresh, hit))

def lookup_agrees(+xs: Fields, +i: Nat, +name: String, +value: String, +unique: {J.unique(xs) == True{} : Bool}, occurs: At(xs, i, name, value)) -> {J.lookup(xs, name) == Some{value} : Maybe<&2, String>}:
  match xs i:
    case Nil{} _:
      Empty.absurd({J.lookup(xs, name) == Some{value} : Maybe<&2, String>}, occurs)
    case J.Field{+k, +v} <> +tail 0n:
      head_agrees(k, v, tail, name, value, occurs)
    case J.Field{+k, +v} <> +tail 1n+p:
      +fresh = Bool.not(J.present(J.lookup(tail, k)))
      +hit = lookup_agrees(tail, p, name, value, B.eq_true_of_and_right(fresh, J.unique(tail), unique), occurs)
      same = no_conflict(k, tail, name, value, String.eq(k, name), {==}, B.eq_true_of_and_left(fresh, J.unique(tail), unique), hit)
      %Equal.sym(Bool, String.eq(k, name), False{}, same) : {Bool.pick(Maybe<&2, String>, _, Some{v}, J.lookup(tail, name)) == Some{value} : Maybe<&2, String>}
      hit

def some_string(m: Maybe<&2, String>) -> String:
  match m:
    case None{}:
      ""
    case Some{s}:
      s

def field_unique(+s: String, +xs: Fields, accepted: {J.parse(s) == Some{xs} : Maybe<&2, Fields>}, +i: Nat, +j: Nat, +key: String, +a: String, +b: String, ha: At(xs, i, key, a), hb: At(xs, j, key, b)) -> {a == b : String}:
  +ok = B.eq_true_of_and_left(J.unique(xs), J.time_valid(J.lookup(xs, "time")), accepted_checked(s, xs, accepted))
  ea = lookup_agrees(xs, i, key, a, ok, ha)
  eb = lookup_agrees(xs, j, key, b, ok, hb)
  Equal.cong(Maybe<&2, String>, String, some_string, Some{a}, Some{b}, Equal.trans(Maybe<&2, String>, Some{a}, J.lookup(xs, key), Some{b}, Equal.sym(Maybe<&2, String>, J.lookup(xs, key), Some{a}, ea), eb))

def head_tail(+k: String, +tail: Fields, +i: Nat, +key: String, +v: String, ek: {k == key : String}, +ok: {Bool.and(Bool.not(J.present(J.lookup(tail, k))), J.unique(tail)) == True{} : Bool}, at: At(tail, i, key, v)) -> Empty:
  +fresh = Bool.not(J.present(J.lookup(tail, k)))
  hit = lookup_agrees(tail, i, key, v, B.eq_true_of_and_right(fresh, J.unique(tail), ok), at)
  tail_clash(k, tail, key, v, ek, B.eq_true_of_and_left(fresh, J.unique(tail), ok), hit)

def position(+xs: Fields, +i: Nat, +j: Nat, +key: String, +a: String, +b: String, unique: {J.unique(xs) == True{} : Bool}, ha: At(xs, i, key, a), hb: At(xs, j, key, b)) -> {i == j : Nat}:
  match xs i j:
    case Nil{} _ _:
      Empty.absurd({i == j : Nat}, ha)
    case J.Field{_, _} <> _ 0n 0n:
      {==}
    case J.Field{+k, _} <> +tail 0n 1n+q:
      (ek, _) = ha
      Empty.absurd({0n == 1n+q : Nat}, head_tail(k, tail, q, key, b, ek, unique, hb))
    case J.Field{+k, _} <> +tail 1n+p 0n:
      (ek, _) = hb
      Empty.absurd({1n+p == 0n : Nat}, head_tail(k, tail, p, key, a, ek, unique, ha))
    case J.Field{+k, _} <> +tail 1n+p 1n+q:
      next = B.eq_true_of_and_right(Bool.not(J.present(J.lookup(tail, k))), J.unique(tail), unique)
      %position(tail, p, q, key, a, b, next, ha, hb) : {1n+p == 1n+_ : Nat}
      {==}

def field_position_unique(+s: String, +xs: Fields, accepted: {J.parse(s) == Some{xs} : Maybe<&2, Fields>}, +i: Nat, +j: Nat, +key: String, +a: String, +b: String, ha: At(xs, i, key, a), hb: At(xs, j, key, b)) -> {i == j : Nat}:
  ok = B.eq_true_of_and_left(J.unique(xs), J.time_valid(J.lookup(xs, "time")), accepted_checked(s, xs, accepted))
  position(xs, i, j, key, a, b, ok, ha, hb)

def Time(+m: Maybe<&2, String>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{+s}:
      &u:Int.U64 -> {Int.U64.read(s) == Some{u} : Maybe<&2, Int.U64>} & {s == Int.U64.show(u) : String}

def time_check(+s: String, +parsed: Maybe<&2, Int.U64>, e: {Int.U64.read(s) == parsed : Maybe<&2, Int.U64>}, h: {J.time_check(s, parsed) == True{} : Bool}) -> Time(Some{s}):
  match parsed:
    case None{}:
      Empty.absurd(Time(Some{s}), B.false_ne_true()(h))
    case Some{+u}:
      (u, (e, S.eq_of_eq_true(s, Int.U64.show(u), h)))

def time(+m: Maybe<&2, String>, h: {J.time_valid(m) == True{} : Bool}) -> Time(m):
  match m:
    case None{}:
      B.false_ne_true()(h)
    case Some{+s}:
      time_check(s, Int.U64.read(s), {==}, h)

def accepted_time(+s: String, +xs: Fields, accepted: {J.parse(s) == Some{xs} : Maybe<&2, Fields>}) -> Time(J.lookup(xs, "time")):
  +m = J.lookup(xs, "time")
  time(m, B.eq_true_of_and_right(J.unique(xs), J.time_valid(m), accepted_checked(s, xs, accepted)))

def parse_if_rejects(+s: String, +xs: Fields, +ok: Bool, e: {J.parse_if(ok, s) == Some{xs} : Maybe<&2, Fields>}) -> {ok == True{} : Bool}:
  match ok:
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, B.false_ne_true()(Equal.cong(Maybe<&2, Fields>, Bool, m => Maybe.is_some(&2, Fields, m), None{}, Some{xs}, e)))
    case True{}:
      {==}

def Suffix(+m: Maybe<&2, String>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{s}:
      {J.whitespace(s) == True{} : Bool}

def framed(+m: Maybe<&2, String>, h: {J.framed(m) == True{} : Bool}) -> Suffix(m):
  match m:
    case None{}:
      B.false_ne_true()(h)
    case Some{s}:
      h

def accepted_suffix(+s: String, +xs: Fields, e: {J.parse(s) == Some{xs} : Maybe<&2, Fields>}) -> Suffix(J.suffix(s, J.Outside{})):
  +m = J.suffix(s, J.Outside{})
  +small = Nat.is_le(String.length(s), 4096n)
  framed(m, B.eq_true_of_and_right(small, J.framed(m), parse_if_rejects(s, xs, Bool.and(small, J.framed(m)), e)))
