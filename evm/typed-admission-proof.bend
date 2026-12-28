import Base
import ./typed.bend as T
import ./typed-json.bend as J
import ./typed-schema.bend as S
import ./typed-schema-proof.bend as D
import ./typed-proof.bend as V
import ../decoding-proof.bend as P
import ../bitcoin/tx.bend as Tx
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/string.bend as Str
import bend-mathlib@0.8.0.0/bool.bend as B

def values(p: J.Parsed) -> T.Values:
  J.Parsed{v, _} = p
  v

def Fit(d: Nat, r: Nat, c: T.Cursor, env: T.Env, p: J.Parsed) -> Type:
  V.Fits(d, r, values(p), c, env)

def Good(+d: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, result: Maybe<&2, J.Parsed>) -> Type:
  P.OnSome(J.Parsed, result, p => Fit(d, r, c, env, p))

def sized(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +k: S.Format, +b: T.Bytes, +tail: T.Values, cs: List<&2, String>, +ok: Bool,
  e: {Nat.is_eq(Tx.len(b), 32n) == ok : Bool}, label: {T.step(c, env) == T.Static{k} : T.Step}, h: V.Fits(1n+p, r, tail, T.next(c), env)) ->
  Good(1n+p, 1n+r, c, env, Bool.pick(Maybe<&2, J.Parsed>, ok, Some{J.Parsed{T.Scalar{k, b, tail}, cs}}, None{})):
  match ok:
    case False{}: Unit{}
    case True{}: (label, (N.eq_of_is_eq(Tx.len(b), 32n, e), h))

def word(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +k: S.Format, +a: Maybe<&2, J.Atomic>, +rest: J.Parsed,
  label: {T.step(c, env) == T.Static{k} : T.Step}, h: Fit(1n+p, r, T.next(c), env, rest)) -> Good(1n+p, 1n+r, c, env, J.word(k, a, rest)):
  match a rest:
    case None{} _: Unit{}
    case Some{J.Atomic{+b, checks}} J.Parsed{+tail, cs}:
      sized(p, r, c, env, k, b, tail, List.append(&2, String, checks, cs), Nat.is_eq(Tx.len(b), 32n), {==}, label, h)

def dynamic(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +k: S.Format, +a: Maybe<&2, T.Bytes>, +rest: J.Parsed,
  label: {T.step(c, env) == T.Dynamic{k} : T.Step}, h: Fit(1n+p, r, T.next(c), env, rest)) -> Good(1n+p, 1n+r, c, env, J.dynamic(k, a, rest)):
  match a rest:
    case None{} _: Unit{}
    case Some{_} J.Parsed{_, _}: (label, h)

def grouped(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +k: S.Format, +ds: S.Schema, +child: T.Cursor, +a: Maybe<&2, J.Parsed>, +rest: J.Parsed,
  label: {T.step(c, env) == T.Nested{k, ds, child} : T.Step}, h: Fit(1n+p, r, T.next(c), env, rest), inner: Good(p, 256n, child, env, a)) ->
  Good(1n+p, 1n+r, c, env, Maybe.bind(&2, J.Parsed, J.Parsed, a, v => Some{J.group(k, ds, v, rest)})):
  match a rest:
    case None{} _: Unit{}
    case Some{J.Parsed{_, _}} J.Parsed{_, _}: (child, (label, (inner, h)))

def nested(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +k: S.Format, +ds: S.Schema, +child: T.Cursor, +xs: Maybe<&2, List<&2, J.Json>>, +rest: J.Parsed,
  label: {T.step(c, env) == T.Nested{k, ds, child} : T.Step}, h: Fit(1n+p, r, T.next(c), env, rest),
  recur: @ys:List<&2, J.Json> -> Good(p, 256n, child, env, J.values(p, 256n, ys, child, env))) ->
  Good(1n+p, 1n+r, c, env, Maybe.bind(&2, List<&2, J.Json>, J.Parsed, xs, ys => Maybe.bind(&2, J.Parsed, J.Parsed, J.values(p, 256n, ys, child, env), v => Some{J.group(k, ds, v, rest)}))):
  match xs:
    case None{}: Unit{}
    case Some{+ys}: grouped(p, r, c, env, k, ds, child, J.values(p, 256n, ys, child, env), rest, label, h, recur(ys))

def one(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +step: T.Step, +v: J.Json, +rest: J.Parsed,
  label: {T.step(c, env) == step : T.Step}, h: Fit(1n+p, r, T.next(c), env, rest),
  recur: @ch:T.Cursor -> @ys:List<&2, J.Json> -> Good(p, 256n, ch, env, J.values(p, 256n, ys, ch, env))) ->
  Good(1n+p, 1n+r, c, env, J.one(step, v, rest, ch => ys => J.values(p, 256n, ys, ch, env))):
  match step:
    case T.Invalid{}: Unit{}
    case T.Static{+k}: word(p, r, c, env, k, J.scalar(k, v), rest, label, h)
    case T.Dynamic{+k}: dynamic(p, r, c, env, k, J.content(k, v), rest, label, h)
    case T.Nested{+k, ds, +ch}: nested(p, r, c, env, k, ds, ch, J.sequence(k, ch, v), rest, label, h, recur(ch))

def cons(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +v: J.Json, +m: Maybe<&2, J.Parsed>, h: Good(1n+p, r, T.next(c), env, m),
  recur: @ch:T.Cursor -> @ys:List<&2, J.Json> -> Good(p, 256n, ch, env, J.values(p, 256n, ys, ch, env))) ->
  Good(1n+p, 1n+r, c, env, Maybe.bind(&2, J.Parsed, J.Parsed, m, rest => J.one(T.step(c, env), v, rest, ch => ys => J.values(p, 256n, ys, ch, env)))):
  match m:
    case None{}: Unit{}
    case Some{rest}: one(p, r, c, env, T.step(c, env), v, rest, {==}, h, recur)

def admitted(+d: Nat, +room: Nat, +xs: List<&2, J.Json>, +c: T.Cursor, +env: T.Env) -> Good(d, room, c, env, J.values(d, room, xs, c, env)):
  match d room xs:
    case 1n+ +p 1n+ +r v <> +tail:
      cons(p, r, c, env, v, J.values(1n+p, r, tail, T.next(c), env), admitted(1n+p, r, tail, T.next(c), env), ch => ys => admitted(p, 256n, ys, ch, env))
    case 1n+_ 1n+_ Nil{}: Unit{}
    case 1n+_ 0n Nil{}: Unit{}
    case 1n+_ 0n _ <> _: Unit{}
    case 0n _ Nil{}: Unit{}
    case 0n _ _ <> _: Unit{}

def Root(+ds: S.Schema, m: Maybe<&2, J.Parsed>) -> Type:
  P.OnSome(J.Parsed, m, p => V.Ordered(T.Record{ds, values(p)}))

def ready(+ds: S.Schema, +m: Maybe<&2, J.Parsed>, clean: D.Yes(T.clean_schema(ds)), h: Good(8n, 256n, T.columns(ds), T.environment(ds), m)) -> Root(ds, m):
  match m:
    case None{}: Unit{}
    case Some{_}: (clean, h)

def ordered(+ds: S.Schema, +xs: Maybe<&2, List<&2, J.Json>>, clean: D.Yes(T.clean_schema(ds))) ->
  Root(ds, Maybe.bind(&2, List<&2, J.Json>, J.Parsed, xs, ys => J.values(8n, 256n, ys, T.columns(ds), T.environment(ds)))):
  match xs:
    case None{}: Unit{}
    case Some{+ys}:
      +c = T.columns(ds)
      +env = T.environment(ds)
      ready(ds, J.values(8n, 256n, ys, c, env), clean, admitted(8n, 256n, ys, c, env))

def root(+ds: S.Schema, +v: J.Json, +ok: Bool, e: {T.clean_schema(ds) == ok : Bool}) ->
  Root(ds, Maybe.bind(&2, Unit, J.Parsed, S.require(ok), _ => Maybe.bind(&2, List<&2, J.Json>, J.Parsed, J.sequence(S.Reference{""}, T.columns(ds), v), ys => J.values(8n, 256n, ys, T.columns(ds), T.environment(ds))))):
  match ok:
    case False{}: Unit{}
    case True{}: ordered(ds, J.sequence(S.Reference{""}, T.columns(ds), v), e)

def valid(candidate: J.Candidate) -> Type:
  J.Candidate{doc, _} = candidate
  V.WellFormed(doc)

def message(+ds: S.Schema, +ms: S.Schema, +d: J.Parsed, +m: Maybe<&2, J.Parsed>, hd: V.Ordered(T.Record{ds, values(d)}), hm: Root(ms, m)) ->
  P.OnSome(J.Candidate, Maybe.bind(&2, J.Parsed, J.Candidate, m, x => Some{J.combine(ds, ms, d, x)}), valid):
  match d m:
    case _ None{}: Unit{}
    case J.Parsed{_, _} Some{J.Parsed{_, _}}: (hd, hm)

def combined(+ds: S.Schema, +ms: S.Schema, +d: Maybe<&2, J.Parsed>, +m: Maybe<&2, J.Parsed>, hd: Root(ds, d), hm: Root(ms, m)) ->
  P.OnSome(J.Candidate, Maybe.bind(&2, J.Parsed, J.Candidate, d, a => Maybe.bind(&2, J.Parsed, J.Candidate, m, b => Some{J.combine(ds, ms, a, b)})), valid):
  match d:
    case None{}: Unit{}
    case Some{v}: message(ds, ms, v, m, hd, hm)

def document(x: J.Request) -> P.OnSome(J.Candidate, J.document(x), valid):
  J.Request{+ds, +ms, +domain, +msg} = x
  combined(ds, ms, J.root(ds, domain), J.root(ms, msg), root(ds, domain, T.clean_schema(ds), {==}), root(ms, msg, T.clean_schema(ms), {==}))

def lift(-A: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, J.Candidate>, good: @x:A -> P.OnSome(J.Candidate, f(x), valid)) ->
  P.OnSome(J.Candidate, Maybe.bind(&2, A, J.Candidate, m, f), valid):
  match m:
    case None{}: Unit{}
    case Some{x}: good(x)

def decoded(v: J.Json) -> P.OnSome(J.Candidate, J.decode(v), valid):
  lift(J.Request, J.resolve(v), J.document, document)

def parsed(v: Maybe<&1, Json.Val>) -> P.OnSome(J.Candidate, J.parsed(v), valid):
  match v:
    case None{}: Unit{}
    case Some{x}: lift(J.Json, J.convert(x), J.decode, decoded)

def bounded(ok: Bool, n: U32, data: Array<U32>) -> P.OnSome(J.Candidate,
  Bool.pick(Array<U32> -> Maybe<&2, J.Candidate>, ok, a => J.parsed(Json.parse.strict.unique.bytes(Bytes.Bytes{n, a}, 9)), _ => None{})(data), valid):
  match ok:
    case False{}: Unit{}
    case True{}: parsed(Json.parse.strict.unique.bytes(Bytes.Bytes{n, data}, 9))

def parse(b: Bytes.Bytes) -> P.OnSome(J.Candidate, J.parse(b), valid):
  Bytes.Bytes{+n, data} = b
  bounded(U32.is_le(n, 65536), n, data)

law admission:
  for b: Bytes.Bytes
  for +doc: T.Document
  for +checks: List<&2, String>
  for accepted: {J.parse(b) == Some{J.Candidate{doc, checks}} : Maybe<&2, J.Candidate>}
  V.WellFormed(doc)

def admission(b, doc, checks, accepted):
  %accepted : P.OnSome(J.Candidate, _, valid)
  parse(b)

# Every earlier name is propositionally unequal, including equal-value duplicates.
def Fresh(names: List<&2, String>, +k: String) -> Type:
  match names:
    case Nil{}: Unit
    case x <> xs: {x != k : String} & Fresh(xs, k)

def Unique(fs: S.Fields, +names: List<&2, String>) -> Type:
  match fs:
    case Nil{}: Unit
    case S.Field{+k, _} <> rest: Fresh(names, k) & Unique(rest, k <> names)

def hit(+names: List<&2, String>, +k: String) -> Bool:
  List.contains(~String, ~String.eq, names, k)

def different(+x: String, +k: String, no: {String.eq(x, k) == False{} : Bool}, same: {x == k : String}) -> Empty:
  h : {String.eq(x, k) == True{} : Bool} = (%same : {String.eq(x, _) == True{} : Bool}; Str.eq_refl(x))
  B.false_ne_true()((%no : {_ == True{} : Bool}; h))

def pair(+x: String, +xs: List<&2, String>, +k: String, +b: Bool, e: {String.eq(x, k) == b : Bool},
  h: {List.any.if(_ => hit(xs, k), b) == False{} : Bool}, next: {hit(xs, k) == False{} : Bool} -> Fresh(xs, k)) -> Fresh(x <> xs, k):
  match b:
    case True{}: Empty.absurd(Fresh(x <> xs, k), B.false_ne_true()(Equal.sym(Bool, True{}, False{}, h)))
    case False{}: (same => different(x, k, e, same), next(h))

def absent(+names: List<&2, String>, +k: String, +h: {hit(names, k) == False{} : Bool}) -> Fresh(names, k):
  match names:
    case Nil{}: Unit{}
    case +x <> +xs:
      pair(x, xs, k, String.eq(x, k), {==}, h, e => absent(xs, k, e))

def Seen(+names: List<&2, String>, m: Maybe<&2, S.Fields>) -> Type:
  P.OnSome(S.Fields, m, fs => Unique(fs, names))

def field(+names: List<&2, String>, +k: String, +t: Maybe<&2, String>, +m: Maybe<&2, S.Fields>,
  h: {hit(names, k) == False{} : Bool}, rest: Seen(k <> names, m)) ->
  Seen(names, Maybe.bind(&2, String, S.Fields, t, ty => Maybe.bind(&2, S.Fields, S.Fields, m, fs => Some{S.Field{k, ty} <> fs}))):
  match t m:
    case None{} _: Unit{}
    case Some{_} None{}: Unit{}
    case Some{_} Some{_}: (absent(names, k, h), rest)

def checked(+names: List<&2, String>, +k: String, +t: Maybe<&2, String>, +m: Maybe<&2, S.Fields>,
  +ok: Bool, e: {Bool.and(S.identifier(k), Bool.not(hit(names, k))) == ok : Bool}, rest: Seen(k <> names, m)) ->
  Seen(names, Maybe.bind(&2, Unit, S.Fields, S.require(ok), _ => Maybe.bind(&2, String, S.Fields, t, ty => Maybe.bind(&2, S.Fields, S.Fields, m, fs => Some{S.Field{k, ty} <> fs})))):
  match ok:
    case False{}: Unit{}
    case True{}: field(names, k, t, m, D.off(hit(names, k), D.also(S.identifier(k), Bool.not(hit(names, k)), e)), rest)

def named(+names: List<&2, String>, +entries: J.Entries, +tail: List<&2, J.Json>, +ok: Bool, +name: Maybe<&2, String>,
  recur: @k:String -> Seen(k <> names, J.fields(tail, k <> names))) ->
  Seen(names, Maybe.bind(&2, Unit, S.Fields, S.require(ok), _ => Maybe.bind(&2, String, S.Fields, name, +k =>
    Maybe.bind(&2, Unit, S.Fields, S.require(S.identifier(k) && Bool.not(hit(names, k))), _ =>
      Maybe.bind(&2, String, S.Fields, J.text(entries, "type"), ty => Maybe.bind(&2, S.Fields, S.Fields, J.fields(tail, k <> names), fs => Some{S.Field{k, ty} <> fs})))))):
  match ok name:
    case False{} _: Unit{}
    case True{} None{}: Unit{}
    case True{} Some{+k}:
      checked(names, k, J.text(entries, "type"), J.fields(tail, k <> names), Bool.and(S.identifier(k), Bool.not(hit(names, k))), {==}, recur(k))

def unique(+xs: List<&2, J.Json>, +names: List<&2, String>) -> Seen(names, J.fields(xs, names)):
  match xs:
    case Nil{}: Unit{}
    case J.Obj{+entries} <> +tail:
      named(names, entries, tail, Nat.is_eq(List.length(&2, J.Entry, entries), 2n), J.text(entries, "name"), k => unique(tail, k <> names))
    case J.Flag{_} <> _: Unit{}
    case J.Number{_} <> _: Unit{}
    case J.Str{_} <> _: Unit{}
    case J.Arr{_} <> _: Unit{}

def distinct_fields(+xs: List<&2, J.Json>, +fs: S.Fields, accepted: {J.fields(xs, []) == Some{fs} : Maybe<&2, S.Fields>}) -> Unique(fs, []):
  P.evidence(S.Fields, vs => Unique(vs, []), J.fields(xs, []), fs, accepted, unique(xs, []))
