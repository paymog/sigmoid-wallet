import Base
import ./typed.bend as T
import ./typed-schema.bend as S
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/bool.bend as B

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def yes(+a: Bool, +b: Bool, h: Yes(Bool.and(a, b))) -> Yes(a):
  B.eq_true_of_and_left(a, b, h)

def also(+a: Bool, +b: Bool, h: Yes(Bool.and(a, b))) -> Yes(b):
  B.eq_true_of_and_right(a, b, h)

type Cut is Data:
  Cut{word: String, rest: T.Bytes}

def push(n: Nat, c: Cut) -> Cut:
  Cut{s, rest} = c
  Cut{SCon{Chr{U32.from_nat(n)}, s}, rest}

def scan(xs: T.Bytes) -> Cut:
  match xs:
    case Nil{}: Cut{"", []}
    case +n <> +rest:
      Bool.pick(Cut, T.delimiter(n), Cut{"", n <> rest}, push(n, scan(rest)))

def mark(xs: T.Bytes) -> Bool:
  match xs:
    case Nil{}: False{}
    case h <> _: T.delimiter(h)

def begins(xs: T.Bytes) -> Bool:
  match xs:
    case 41n <> _: True{}
    case _: False{}

def stop(+xs: T.Bytes, ok: Yes(mark(xs))) -> {scan(xs) == Cut{"", xs} : Cut}:
  match xs:
    case Nil{}: {==}
    case +n <> +rest:
      %Equal.sym(Bool, T.delimiter(n), True{}, ok) : {Bool.pick(Cut, _, Cut{"", xs}, push(n, scan(rest))) == Cut{"", xs} : Cut}
      {==}

def off(+b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}: Empty.absurd({True{} == False{} : Bool}, B.false_ne_true()(h))
    case False{}: {==}

def scanned(+s: String, +xs: T.Bytes, +ok: Yes(T.clean(s)), end: Yes(mark(xs))) -> {scan(T.token(s, xs)) == Cut{s, xs} : Cut}:
  match s:
    case SNil{}: stop(xs, end)
    case SCon{Chr{+c}, +rest}:
      +n = U32.to_nat(c)
      +clean = T.clean(rest)
      +d = T.delimiter(n)
      +t = T.token(rest, xs)
      step = scanned(rest, xs, also(Bool.not(d), clean, ok), end)
      %Equal.sym(Bool, d, False{}, off(d, yes(Bool.not(d), clean, ok))) : {Bool.pick(Cut, _, Cut{"", n <> t}, push(n, scan(t))) == Cut{s, xs} : Cut}
      %Equal.sym(Cut, scan(t), Cut{rest, xs}, step) : {push(n, _) == Cut{s, xs} : Cut}
      %L.u32_from_to_nat(c) : {push(n, Cut{rest, xs}) == Cut{SCon{Chr{_}, rest}, xs} : Cut}
      {==}

def word(c: Cut) -> String:
  Cut{s, _} = c
  s

def suffix(c: Cut) -> T.Bytes:
  Cut{_, xs} = c
  xs

def invert(+a: String, +b: String, +x: T.Bytes, +y: T.Bytes,
  la: Yes(T.clean(a)), lb: Yes(T.clean(b)), ex: Yes(mark(x)), ey: Yes(mark(y)), e: {T.token(a, x) == T.token(b, y) : T.Bytes}) -> {Cut{a, x} == Cut{b, y} : Cut}:
  %scanned(a, x, la, ex) : {_ == Cut{b, y} : Cut}
  %scanned(b, y, lb, ey) : {scan(T.token(a, x)) == _ : Cut}
  Equal.cong(T.Bytes, Cut, scan, T.token(a, x), T.token(b, y), e)

def tail(xs: T.Bytes) -> T.Bytes:
  match xs:
    case Nil{}: []
    case _ <> rest: rest

def after(c: Cut) -> T.Bytes:
  tail(suffix(c))

def next(+fs: S.Fields, +x: T.Bytes) -> Yes(mark(T.fields(fs, False{}, x))):
  match fs:
    case Nil{}: {==}
    case S.Field{_, _} <> _: {==}

def not_empty(+first: Bool, +s: String, +xs: T.Bytes, +ys: T.Bytes, clean: Yes(T.clean(s)), e: {41n <> xs == T.comma(first, T.token(s, 32n <> ys)) : T.Bytes}) -> Empty:
  match first:
    case False{}:
      B.false_ne_true()(Equal.sym(Bool, True{}, False{}, Equal.cong(T.Bytes, Bool, begins, 41n <> xs, 44n <> T.token(s, 32n <> ys), e)))
    case True{}:
      h = invert("", s, 41n <> xs, 32n <> ys, {==}, clean, {==}, {==}, e)
      B.false_ne_true()(Equal.sym(Bool, True{}, False{}, Equal.cong(Cut, Bool, z => begins(suffix(z)), Cut{"", 41n <> xs}, Cut{s, 32n <> ys}, h)))

def strip(+first: Bool, +x: T.Bytes, +y: T.Bytes, e: {T.comma(first, x) == T.comma(first, y) : T.Bytes}) -> {x == y : T.Bytes}:
  match first:
    case True{}: e
    case False{}: Equal.cong(T.Bytes, T.Bytes, tail, 44n <> x, 44n <> y, e)

def type_ok(+n: String, +t: String, +fs: S.Fields, h: Yes(T.clean_fields(S.Field{n, t} <> fs))) -> Yes(T.clean(t)):
  yes(T.clean(t), T.clean_fields(fs), also(T.clean(n), Bool.and(T.clean(t), T.clean_fields(fs)), h))

def rest_ok(+n: String, +t: String, +fs: S.Fields, h: Yes(T.clean_fields(S.Field{n, t} <> fs))) -> Yes(T.clean_fields(fs)):
  also(T.clean(t), T.clean_fields(fs), also(T.clean(n), Bool.and(T.clean(t), T.clean_fields(fs)), h))

def FieldsEqual(-a: S.Fields, -b: S.Fields, -x: T.Bytes, -y: T.Bytes) -> Type:
  {a == b : S.Fields} & {x == y : T.Bytes}

def chain(+a: S.Fields, +b: S.Fields, +x: T.Bytes, +y: T.Bytes, -A: Type, h: FieldsEqual(a, b, x, y), k: {a == b : S.Fields} -> {x == y : T.Bytes} -> A) -> A:
  (fs, e) = h
  k(fs, e)

def fields(+a: S.Fields, +b: S.Fields, +first: Bool, +x: T.Bytes, +y: T.Bytes,
  +ha: Yes(T.clean_fields(a)), +hb: Yes(T.clean_fields(b)), e: {T.fields(a, first, x) == T.fields(b, first, y) : T.Bytes}) -> FieldsEqual(a, b, x, y):
  match a b:
    case Nil{} Nil{}:
      ({==}, Equal.cong(T.Bytes, T.Bytes, tail, 41n <> x, 41n <> y, e))
    case Nil{} S.Field{+m, +u} <> +bs:
      Empty.absurd(FieldsEqual(a, b, x, y), not_empty(first, u, x, T.token(m, T.fields(bs, False{}, y)), type_ok(m, u, bs, hb), e))
    case S.Field{+n, +t} <> +as_ Nil{}:
      Empty.absurd(FieldsEqual(a, b, x, y), not_empty(first, t, y, T.token(n, T.fields(as_, False{}, x)), type_ok(n, t, as_, ha), Equal.sym(T.Bytes, T.fields(a, first, x), T.fields(b, first, y), e)))
    case S.Field{+n, +t} <> +as_ S.Field{+m, +u} <> +bs:
      +p = T.fields(as_, False{}, x)
      +q = T.fields(bs, False{}, y)
      +l : T.Bytes = 32n <> T.token(n, p)
      +r : T.Bytes = 32n <> T.token(m, q)
      +types = invert(t, u, l, r, type_ok(n, t, as_, ha), type_ok(m, u, bs, hb), {==}, {==}, strip(first, T.token(t, l), T.token(u, r), e))
      ty = Equal.cong(Cut, String, word, Cut{t, l}, Cut{u, r}, types)
      +names = invert(n, m, p, q, yes(T.clean(n), Bool.and(T.clean(t), T.clean_fields(as_)), ha), yes(T.clean(m), Bool.and(T.clean(u), T.clean_fields(bs)), hb), next(as_, x), next(bs, y), Equal.cong(Cut, T.Bytes, after, Cut{t, l}, Cut{u, r}, types))
      name = Equal.cong(Cut, String, word, Cut{n, p}, Cut{m, q}, names)
      eq = Equal.cong(Cut, T.Bytes, suffix, Cut{n, p}, Cut{m, q}, names)
      h = fields(as_, bs, False{}, x, y, rest_ok(n, t, as_, ha), rest_ok(m, u, bs, hb), eq)
      chain(as_, bs, x, y, FieldsEqual(a, b, x, y), h, rest => last =>
        (%name : FieldsEqual(a, S.Field{_, u} <> bs, x, y);
         %ty : FieldsEqual(a, S.Field{n, _} <> bs, x, y);
         %rest : FieldsEqual(a, S.Field{n, t} <> _, x, y);
         ({==}, last)))

def full(xs: T.Bytes) -> Bool:
  match xs:
    case Nil{}: False{}
    case _ <> _: True{}

def nonempty(+s: String, +xs: T.Bytes, e: {[] == T.token(s, 40n <> xs) : T.Bytes}) -> Empty:
  match s:
    case SNil{}: B.false_ne_true()(Equal.cong(T.Bytes, Bool, mark, [], 40n <> xs, e))
    case SCon{Chr{c}, tail_}:
      B.false_ne_true()(Equal.cong(T.Bytes, Bool, full, [], U32.to_nat(c) <> T.token(tail_, 40n <> xs), e))

law schema_binding:
  for +a: S.Schema
  for +b: S.Schema
  for +ha: Yes(T.clean_schema(a))
  for +hb: Yes(T.clean_schema(b))
  for e: {T.definitions(a) == T.definitions(b) : T.Bytes}
  {a == b : S.Schema}

def schema_binding(a, b, ha, hb, e):
  match a b:
    case Nil{} Nil{}: {==}
    case Nil{} S.Decl{+n, fs} <> xs:
      Empty.absurd({a == b : S.Schema}, nonempty(n, T.fields(fs, True{}, T.definitions(xs)), e))
    case S.Decl{+n, fs} <> xs Nil{}:
      Empty.absurd({a == b : S.Schema}, nonempty(n, T.fields(fs, True{}, T.definitions(xs)), Equal.sym(T.Bytes, T.definitions(a), [], e)))
    case S.Decl{+n, +fs} <> +xs S.Decl{+m, +gs} <> +ys:
      +p : T.Bytes = 40n <> T.fields(fs, True{}, T.definitions(xs))
      +q : T.Bytes = 40n <> T.fields(gs, True{}, T.definitions(ys))
      +fc = T.clean_fields(fs)
      +gc = T.clean_fields(gs)
      +xc = T.clean_schema(xs)
      +yc = T.clean_schema(ys)
      +left = also(T.clean(n), Bool.and(fc, xc), ha)
      +right = also(T.clean(m), Bool.and(gc, yc), hb)
      +names = invert(n, m, p, q, yes(T.clean(n), Bool.and(fc, xc), ha), yes(T.clean(m), Bool.and(gc, yc), hb), {==}, {==}, e)
      name = Equal.cong(Cut, String, word, Cut{n, p}, Cut{m, q}, names)
      h = fields(fs, gs, True{}, T.definitions(xs), T.definitions(ys), yes(fc, xc, left), yes(gc, yc, right), Equal.cong(Cut, T.Bytes, after, Cut{n, p}, Cut{m, q}, names))
      chain(fs, gs, T.definitions(xs), T.definitions(ys), {a == b : S.Schema}, h, decl => last =>
        (%name : {a == S.Decl{_, gs} <> ys : S.Schema};
         %decl : {a == S.Decl{n, _} <> ys : S.Schema};
         %schema_binding(xs, ys, also(fc, xc, left), also(gc, yc, right), last) : {a == S.Decl{n, fs} <> _ : S.Schema};
         {==}))
