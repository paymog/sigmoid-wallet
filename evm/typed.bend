import Base
import ./typed-schema.bend as S
import ../preimage.bend as P

def Bytes() -> Data:
  List<&2, Nat>

# The cursor assigns a resolved type to every position, including array elements.
type Cursor is Data:
  Columns{fields: S.Fields}
  Repeat{element: S.Format}

def next(c: Cursor) -> Cursor:
  match c:
    case Columns{_ <> rest}: Columns{rest}
    case _: c

def current(c: Cursor) -> Maybe<&2, S.Format>:
  match c:
    case Columns{S.Field{_, t} <> _}: S.kind(t)
    case Columns{Nil{}}: None{}
    case Repeat{k}: Some{k}

def columns(ds: S.Schema) -> Cursor:
  match ds:
    case S.Decl{_, fs} <> _: Columns{fs}
    case Nil{}: Columns{[]}

type Env is Data:
  Env{table: S.Table, sorted: S.Schema}

def environment(+ds: S.Schema) -> Env:
  Env{S.resolve(8n, ds, []), List.sort(~S.Decl, ~(a => b => String.is_lt(S.name(a), S.name(b))), ds)}

type Step is Data:
  Invalid{}
  Static{format: S.Format}
  Dynamic{format: S.Format}
  Nested{format: S.Format, schema: S.Schema, cursor: Cursor}

def nested(r: Maybe<&2, S.Resolved>, n: String, sorted: S.Schema) -> Step:
  match r:
    case None{}: Invalid{}
    case Some{d}:
      +ds = S.schema(d, sorted)
      Nested{S.Reference{n}, ds, columns(ds)}

def classify(k: Maybe<&2, S.Format>, env: Env) -> Step:
  match k:
    case None{}: Invalid{}
    case Some{S.Items{n, +element}}: Nested{S.Items{n, element}, [], Repeat{element}}
    case Some{S.Reference{+n}}:
      Env{table, sorted} = env
      nested(S.get(table, n), n, sorted)
    case Some{S.Blob{}}: Dynamic{S.Blob{}}
    case Some{S.Utf8{}}: Dynamic{S.Utf8{}}
    case Some{fmt}: Static{fmt}

def step(c: Cursor, env: Env) -> Step:
  classify(current(c), env)

type Values is Data:
  Stop{}
  Scalar{format: S.Format, word: Bytes, rest: Values}
  Content{format: S.Format, utf8_or_bytes: Bytes, rest: Values}
  Group{format: S.Format, schema: S.Schema, children: Values, rest: Values}

type Record is Data:
  Record{schema: S.Schema, values: Values}

type Document is Data:
  Document{domain: Record, message: Record}

# A delimiter-free token followed by its punctuation and the remaining grammar.
def delimiter(+n: Nat) -> Bool:
  Nat.is_eq(n, 32n) || Nat.is_eq(n, 40n) || Nat.is_eq(n, 41n) || Nat.is_eq(n, 44n)

def clean(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{Chr{c}, rest}: Bool.not(delimiter(U32.to_nat(c))) && clean(rest)

def clean_fields(fs: S.Fields) -> Bool:
  match fs:
    case Nil{}: True{}
    case S.Field{n, t} <> rest: clean(n) && (clean(t) && clean_fields(rest))

def clean_schema(ds: S.Schema) -> Bool:
  match ds:
    case Nil{}: True{}
    case S.Decl{n, fs} <> tail: clean(n) && (clean_fields(fs) && clean_schema(tail))

def token(s: String, rest: Bytes) -> Bytes:
  match s:
    case SNil{}: rest
    case SCon{Chr{c}, tail}: U32.to_nat(c) <> token(tail, rest)

def comma(first: Bool, rest: Bytes) -> Bytes:
  match first:
    case True{}: rest
    case False{}: 44n <> rest

def fields(fs: S.Fields, first: Bool, rest: Bytes) -> Bytes:
  match fs:
    case Nil{}: 41n <> rest
    case S.Field{n, t} <> tail:
      comma(first, token(t, 32n <> token(n, fields(tail, False{}, rest))))

def definitions(ds: S.Schema) -> Bytes:
  match ds:
    case Nil{}: []
    case S.Decl{n, fs} <> rest:
      token(n, 40n <> fields(fs, True{}, definitions(rest)))

def header(ds: S.Schema, rest: P.Preimage) -> P.Preimage:
  match ds:
    case Nil{}: rest
    case d <> tail: P.Hashed{P.Raw{definitions(d <> tail), P.End{}}, rest}

def encode(vs: Values) -> P.Preimage:
  match vs:
    case Stop{}: P.End{}
    case Scalar{_, b, tail}: P.Raw{b, encode(tail)}
    case Content{_, b, tail}: P.Hashed{P.Raw{b, P.End{}}, encode(tail)}
    case Group{_, ds, children, tail}: P.Hashed{header(ds, encode(children)), encode(tail)}

def record(r: Record) -> P.Preimage:
  Record{ds, vs} = r
  P.Hashed{P.Raw{definitions(ds), P.End{}}, encode(vs)}

def signing(d: Document) -> P.Preimage:
  Document{domain, message} = d
  P.Raw{[25n, 1n], P.Hashed{record(domain), P.Hashed{record(message), P.End{}}}}
