import Base
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int

type SpotField is Data:
  Field{name: String, value: String}

def lookup(xs: List<&2, SpotField>, +name: String) -> Maybe<&2, String>:
  match xs:
    case Nil{}:
      None{}
    case Field{k, v} <> tail:
      Bool.pick(Maybe<&2, String>, String.eq(k, name), Some{v}, lookup(tail, name))

def present(m: Maybe<&2, String>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def unique(xs: List<&2, SpotField>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Field{name, _} <> +tail:
      Bool.and(Bool.not(present(lookup(tail, name))), unique(tail))

def time_check(+s: String, parsed: Maybe<&2, Int.U64>) -> Bool:
  match parsed:
    case None{}:
      False{}
    case Some{u}:
      String.eq(s, Int.U64.show(u))

def time_valid(text: Maybe<&2, String>) -> Bool:
  match text:
    case None{}:
      False{}
    case Some{+s}:
      time_check(s, Int.U64.read(s))

def scalar(time: Bool, v: Json.Val) -> Maybe<&2, String>:
  match time v:
    case True{} Json.Num{s}:
      Some{Bytes.to_string(s)}
    case False{} Json.Str{s}:
      Some{Bytes.to_string(s)}
    case _ _:
      None{}

def known(+name: String) -> Bool:
  String.eq(name, "time") || String.eq(name, "type") || String.eq(name, "hyperliquidChain") || String.eq(name, "signatureChainId") || String.eq(name, "token") || String.eq(name, "destination") || String.eq(name, "amount")

def field_value(ok: Bool, time: Bool, v: Json.Val) -> Maybe<&2, String>:
  match ok:
    case True{}:
      scalar(time, v)
    case False{}:
      None{}

def fields(xs: List<&1, Bytes.Bytes & Json.Val>) -> Maybe<&2, List<&2, SpotField>>:
  match xs:
    case Nil{}:
      Some{[]}
    case (k, v) <> tail:
      do Maybe<&2, List<&2, SpotField>>:
        +name : String = Bytes.to_string(k)
        value : String <- field_value(known(name), String.eq(name, "time"), v)
        rest : List<&2, SpotField> <- fields(tail)
        return Field{name, value} <> rest

def object(root: Maybe<&1, Json.Val>) -> Maybe<&2, List<&2, SpotField>>:
  match root:
    case Some{Json.Obj{a <> b <> c <> d <> e <> f <> g <> Nil{}}}:
      fields([a, b, c, d, e, f, g])
    case _:
      None{}

type Quote is Data:
  Outside{}
  Inside{}
  Escaped{}

def next(q: Quote, +c: U32) -> Quote:
  match q:
    case Outside{}:
      Bool.pick(Quote, U32.is_eq(c, 34), Inside{}, Outside{})
    case Inside{}:
      Bool.pick(Quote, U32.is_eq(c, 92), Escaped{}, Bool.pick(Quote, U32.is_eq(c, 34), Outside{}, Inside{}))
    case Escaped{}:
      Inside{}

def closing(q: Quote, c: U32) -> Bool:
  match q:
    case Outside{}:
      U32.is_eq(c, 125)
    case _:
      False{}

# Spot objects are flat. A brace in a string does not end the object.
def suffix_go(s: String, +q: Quote, ascii: Bool, closed: Bool) -> Maybe<&2, String>:
  match s ascii closed:
    case SNil{} True{} True{}:
      Some{SNil{}}
    case SCon{h, tail} True{} True{}:
      Some{SCon{h, tail}}
    case SCon{Chr{+c}, tail} True{} False{}:
      suffix_go(tail, next(q, c), U32.is_lt(c, 128), closing(q, c))
    case _ _ _:
      None{}

def suffix(s: String, q: Quote) -> Maybe<&2, String>:
  suffix_go(s, q, True{}, False{})

def whitespace(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, tail}:
      Bool.and(Json.is_ws(c), whitespace(tail))

def framed(rest: Maybe<&2, String>) -> Bool:
  match rest:
    case None{}:
      False{}
    case Some{s}:
      whitespace(s)

def valid(+xs: List<&2, SpotField>) -> Bool:
  Bool.and(unique(xs), time_valid(lookup(xs, "time")))

def guard(ok: Bool, xs: List<&2, SpotField>) -> Maybe<&2, List<&2, SpotField>>:
  match ok:
    case True{}:
      Some{xs}
    case False{}:
      None{}

def checked(m: Maybe<&2, List<&2, SpotField>>) -> Maybe<&2, List<&2, SpotField>>:
  match m:
    case Some{+xs}:
      guard(valid(xs), xs)
    case None{}:
      None{}

def parse_if(ok: Bool, s: String) -> Maybe<&2, List<&2, SpotField>>:
  match ok:
    case True{}:
      checked(object(Json.parse.strict.bytes(Bytes.from_string(s), 1)))
    case False{}:
      None{}

def parse(+s: String) -> Maybe<&2, List<&2, SpotField>>:
  parse_if(Bool.and(Nat.is_le(String.length(s), 4096n), framed(suffix(s, Outside{}))), s)
