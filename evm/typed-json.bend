import Base
import ./typed-schema.bend as S
import ./typed.bend as T
import ../bitcoin/tx.bend as Tx
import ../decoding.bend as D
import ../spend/rules.bend as R
import ../amount-word.bend as W
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as J
import bend-kit-bytes@0.3.3.3/bytes.bend as B

# Preserve numeric lexemes and decoded UTF-8 bytes. Reject null, not a typed value.
type Json is Data:
  Flag{v: Bool}
  Number{s: String}
  Str{s: String}
  Arr{values: List<&2, Json>}
  Obj{entries: List<&2, Entry>}

type Entry is Data:
  Entry{key: String, value: Json}

def Entries() -> Data:
  List<&2, Entry>

def array(v: Json) -> Maybe<&2, List<&2, Json>>:
  match v:
    case Arr{xs}: Some{xs}
    case _: None{}

def object(v: Json) -> Maybe<&2, Entries>:
  match v:
    case Obj{xs}: Some{xs}
    case _: None{}

def convert(v: J.Val) -> Maybe<&2, Json>:
  match v:
    case J.Null{}: None{}
    case J.Flag{b}: Some{Flag{b}}
    case J.Num{s}: Some{Number{B.to_string(s)}}
    case J.Str{s}: Some{Str{B.to_string(s)}}
    case J.Arr{Nil{}}: Some{Arr{[]}}
    case J.Arr{h <> tail}:
      do Maybe<&2, Json>:
        x : Json <- convert(h)
        rest : Json <- convert(J.Arr{tail})
        items : List<&2, Json> <- array(rest)
        return Arr{x <> items}
    case J.Obj{Nil{}}: Some{Obj{[]}}
    case J.Obj{(key, h) <> tail}:
      do Maybe<&2, Json>:
        x : Json <- convert(h)
        rest : Json <- convert(J.Obj{tail})
        items : Entries <- object(rest)
        return Obj{Entry{B.to_string(key), x} <> items}

def field(xs: Entries, +name: String) -> Maybe<&2, Json>:
  match xs:
    case Nil{}: None{}
    case Entry{k, v} <> rest:
      Bool.pick(Unit -> Maybe<&2, Json>, String.eq(k, name), _ => Some{v}, _ => field(rest, name))(Unit{})

def string(v: Json) -> Maybe<&2, String>:
  match v:
    case Str{s}: Some{s}
    case _: None{}

def text(+xs: Entries, k: String) -> Maybe<&2, String>:
  do Maybe<&2, String>:
    v : Json <- field(xs, k)
    string(v)

def fields(xs: List<&2, Json>, +names: List<&2, String>) -> Maybe<&2, S.Fields>:
  match xs:
    case Nil{}: Some{[]}
    case Obj{+entries} <> rest:
      do Maybe<&2, S.Fields>:
        S.require(Nat.is_eq(List.length(&2, Entry, entries), 2n))
        +name : String <- text(entries, "name")
        S.require(S.identifier(name) && Bool.not(List.contains(~String, ~String.eq, names, name)))
        t : String <- text(entries, "type")
        tail : S.Fields <- fields(rest, name <> names)
        return S.Field{name, t} <> tail
    case _: None{}

def declarations(xs: Entries) -> Maybe<&2, S.Schema>:
  match xs:
    case Nil{}: Some{[]}
    case Entry{+n, Arr{+vs}} <> rest:
      do Maybe<&2, S.Schema>:
        S.require(S.custom(S.base(n)) && Nat.is_le(List.length(&2, Json, vs), 64n))
        fs : S.Fields <- fields(vs, [])
        tail : S.Schema <- declarations(rest)
        return S.Decl{n, fs} <> tail
    case _: None{}

def sorted(types: Json) -> Maybe<&2, S.Schema>:
  do Maybe<&2, S.Schema>:
    +xs : Entries <- object(types)
    S.require(Nat.is_le(List.length(&2, Entry, xs), 32n))
    ds : S.Schema <- declarations(xs)
    return List.sort(~S.Decl, ~(a => b => String.is_lt(S.name(a), S.name(b))), ds)

def zeros(n: Nat) -> T.Bytes:
  List.replicate(Nat, n, 0n)

def safe(+s: String) -> Bool:
  +n = String.length(s)
  Nat.is_lt(n, 16n) || (Nat.is_eq(n, 16n) && String.is_lt(s, "9007199254740992"))

def integer(+signed: Bool, +bits: Nat, number: Bool, +s: String) -> Maybe<&2, T.Bytes>:
  +neg = String.starts_with(s, "-")
  +digits = Bool.pick(String, neg, String.drop(s, 1n), s)
  do Maybe<&2, T.Bytes>:
    S.require(Nat.is_le(String.length(digits), 78n) && R.decimal_text(digits) && Bool.not(neg && (Bool.not(signed) || String.eq(digits, "0"))) && (Bool.not(number) || safe(digits)))
    _ : Word(bits) <- Int.Int.read(bits, signed, 10, s)
    w : Word(256n) <- Int.Int.read(256n, signed, 10, s)
    return W.octets(32n, w, [])

def hex(+s: String) -> Maybe<&2, T.Bytes>:
  do Maybe<&2, T.Bytes>:
    S.require(String.starts_with(s, "0x") && Nat.is_eq(Nat.mod(String.length(s), 2n), 0n))
    D.hex(String.drop(s, 2n))

type Parsed is Data:
  Parsed{values: T.Values, checks: List<&2, String>}

type Atomic is Data:
  Atomic{bytes: T.Bytes, checks: List<&2, String>}

def scalar(k: S.Format, v: Json) -> Maybe<&2, Atomic>:
  match k v:
    case S.Boolean{} Flag{b}:
      Some{Atomic{Tx.cat(zeros(31n), [Bool.pick(Nat, b, 1n, 0n)]), []}}
    case S.Integer{sign, n} Number{s}:
      do Maybe<&2, Atomic>:
        b : T.Bytes <- integer(sign, n, True{}, s)
        return Atomic{b, []}
    case S.Integer{sign, n} Str{s}:
      do Maybe<&2, Atomic>:
        b : T.Bytes <- integer(sign, n, False{}, s)
        return Atomic{b, []}
    case S.Address{} Str{+s}:
      do Maybe<&2, Atomic>:
        S.require(Nat.is_eq(String.length(s), 42n))
        b : T.Bytes <- hex(s)
        return Atomic{Tx.cat(zeros(12n), b), Bool.pick(List<&2, String>, String.eq(s, D.hex_text(s)), [], [String.drop(s, 2n)])}
    case S.Fixed{+n} Str{s}:
      do Maybe<&2, Atomic>:
        +b : T.Bytes <- hex(s)
        S.require(Nat.is_eq(Tx.len(b), n))
        return Atomic{Tx.cat(b, zeros(Nat.sub(32n, n))), []}
    case _ _: None{}

def content(k: S.Format, v: Json) -> Maybe<&2, T.Bytes>:
  match k v:
    case S.Blob{} Str{s}: hex(s)
    case S.Utf8{} Str{s}: Some{Tx.octets(s)}
    case _ _: None{}

def order(fs: S.Fields, +xs: Entries) -> Maybe<&2, List<&2, Json>>:
  match fs:
    case Nil{}: Some{[]}
    case S.Field{n, _} <> rest:
      do Maybe<&2, List<&2, Json>>:
        v : Json <- field(xs, n)
        tail : List<&2, Json> <- order(rest, xs)
        return v <> tail

def sequence(k: S.Format, c: T.Cursor, v: Json) -> Maybe<&2, List<&2, Json>>:
  match k c v:
    case S.Items{+n, _} _ Arr{+xs}:
      +len = List.length(&2, Json, xs)
      Bool.pick(Maybe<&2, List<&2, Json>>, Nat.is_le(len, 256n) && (Nat.is_eq(n, 0n) || Nat.is_eq(n, len)), Some{xs}, None{})
    case S.Reference{_} T.Columns{+fs} Obj{+xs}:
      do Maybe<&2, List<&2, Json>>:
        S.require(Nat.is_eq(List.length(&2, Entry, xs), List.length(&2, S.Field, fs)))
        order(fs, xs)
    case _ _ _: None{}

def group(k: S.Format, ds: S.Schema, inside: Parsed, rest: Parsed) -> Parsed:
  Parsed{children, checks} = inside
  Parsed{tail, cs} = rest
  Parsed{T.Group{k, ds, children, tail}, List.append(&2, String, checks, cs)}

def word(k: S.Format, a: Maybe<&2, Atomic>, rest: Parsed) -> Maybe<&2, Parsed>:
  match a rest:
    case Some{Atomic{+b, checks}} Parsed{tail, cs}:
      Bool.pick(Maybe<&2, Parsed>, Nat.is_eq(Tx.len(b), 32n), Some{Parsed{T.Scalar{k, b, tail}, List.append(&2, String, checks, cs)}}, None{})
    case _ _: None{}

def dynamic(k: S.Format, data: Maybe<&2, T.Bytes>, rest: Parsed) -> Maybe<&2, Parsed>:
  match data rest:
    case Some{b} Parsed{tail, cs}: Some{Parsed{T.Content{k, b, tail}, cs}}
    case _ _: None{}

def one(step: T.Step, v: Json, rest: Parsed, recur: T.Cursor -> List<&2, Json> -> Maybe<&2, Parsed>) -> Maybe<&2, Parsed>:
  match step:
    case T.Invalid{}: None{}
    case T.Static{+k}: word(k, scalar(k, v), rest)
    case T.Dynamic{+k}: dynamic(k, content(k, v), rest)
    case T.Nested{+k, ds, +c}:
      do Maybe<&2, Parsed>:
        xs : List<&2, Json> <- sequence(k, c, v)
        inside : Parsed <- recur(c, xs)
        return group(k, ds, inside, rest)

def values(depth: Nat, room: Nat, xs: List<&2, Json>, +c: T.Cursor, +env: T.Env) -> Maybe<&2, Parsed>:
  match depth room xs:
    case _ _ Nil{}: Some{Parsed{T.Stop{}, []}}
    case 1n+ +p 1n+r v <> tail:
      do Maybe<&2, Parsed>:
        rest : Parsed <- values(1n+p, r, tail, T.next(c), env)
        one(T.step(c, env), v, rest, cursor => items => values(p, 256n, items, cursor, env))
    case _ _ _: None{}

def root(+ds: S.Schema, v: Json) -> Maybe<&2, Parsed>:
  +c = T.columns(ds)
  do Maybe<&2, Parsed>:
    S.require(T.clean_schema(ds))
    xs : List<&2, Json> <- sequence(S.Reference{""}, c, v)
    values(8n, 256n, xs, c, T.environment(ds))

type Candidate is Data:
  Candidate{doc: T.Document, checks: List<&2, String>}

def combine(ds: S.Schema, ms: S.Schema, domain: Parsed, message: Parsed) -> Candidate:
  Parsed{d, a} = domain
  Parsed{m, b} = message
  Candidate{T.Document{T.Record{ds, d}, T.Record{ms, m}}, List.append(&2, String, a, b)}

type Request is Data:
  Request{ds: S.Schema, ms: S.Schema, domain: Json, message: Json}

def document(x: Request) -> Maybe<&2, Candidate>:
  Request{+ds, +ms, domain, message} = x
  do Maybe<&2, Candidate>:
    d : Parsed <- root(ds, domain)
    m : Parsed <- root(ms, message)
    return combine(ds, ms, d, m)

def resolve(v: Json) -> Maybe<&2, Request>:
  do Maybe<&2, Request>:
    +xs : Entries <- object(v)
    S.require(Nat.is_eq(List.length(&2, Entry, xs), 4n))
    +primary : String <- text(xs, "primaryType")
    S.require(Bool.not(String.eq(primary, "EIP712Domain")))
    types : Json <- field(xs, "types")
    +all : S.Schema <- sorted(types)
    domain : Json <- field(xs, "domain")
    message : Json <- field(xs, "message")
    dd : S.Decl <- S.lookup(all, "EIP712Domain")
    S.require(S.standard(dd))
    +table : S.Table = S.resolve(8n, all, [])
    dr : S.Resolved <- S.get(table, "EIP712Domain")
    mr : S.Resolved <- S.get(table, primary)
    +ds : S.Schema = S.schema(dr, all)
    +ms : S.Schema = S.schema(mr, all)
    S.require(Nat.is_eq(List.length(&2, S.Decl, ms), Nat.sub(List.length(&2, S.Decl, all), Bool.pick(Nat, S.member(ms, "EIP712Domain"), 0n, 1n))))
    return Request{ds, ms, domain, message}

def decode(v: Json) -> Maybe<&2, Candidate>:
  Maybe.bind(&2, Request, Candidate, resolve(v), document)

def parsed(v: Maybe<&1, J.Val>) -> Maybe<&2, Candidate>:
  match v:
    case None{}: None{}
    case Some{x}:
      do Maybe<&2, Candidate>:
        root : Json <- convert(x)
        decode(root)

def parse(b: B.Bytes) -> Maybe<&2, Candidate>:
  B.Bytes{+n, data} = b
  Bool.pick(Array<U32> -> Maybe<&2, Candidate>, U32.is_le(n, 65536), a => parsed(J.parse.strict.unique.bytes(B.Bytes{n, a}, 9)), _ => None{})(data)
