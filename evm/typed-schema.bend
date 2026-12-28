import Base
import ../spend/rules.bend as R

type Format is Data:
  Boolean{}
  Address{}
  Integer{signed: Bool, bits: Nat}
  Fixed{size: Nat}
  Blob{}
  Utf8{}
  Reference{name: String}
  Items{size: Nat, element: Format}

type Field is Data:
  Field{name: String, spelling: String}

def Fields() -> Data:
  List<&2, Field>

type Decl is Data:
  Decl{name: String, fields: Fields}

def Schema() -> Data:
  List<&2, Decl>

def require(ok: Bool) -> Maybe<&2, Unit>:
  Bool.pick(Maybe<&2, Unit>, ok, Some{Unit{}}, None{})

def initial(+c: Char) -> Bool:
  Char.is_alpha(c) || Char.is_eq(c, '_') || Char.is_eq(c, '$')

def identifier(s: String) -> Bool:
  match s:
    case SNil{}: False{}
    case SCon{c, +tail}:
      initial(c) && Nat.is_lt(String.length(tail), 64n) && R.all(+x => initial(x) || Char.is_digit(x), tail)

def size(+s: String) -> Maybe<&2, Nat>:
  do Maybe<&2, Nat>:
    require(Nat.is_le(String.length(s), 3n) && R.decimal_text(s))
    +n : Nat <- Nat.read(s)
    require(Nat.is_lt(0n, n) && Nat.is_le(n, 256n))
    return n

def sized(bytes: Bool, signed: Bool, s: String) -> Maybe<&2, Format>:
  match bytes:
    case True{}:
      do Maybe<&2, Format>:
        +n : Nat <- size(s)
        require(Nat.is_le(n, 32n))
        return Fixed{n}
    case False{}:
      do Maybe<&2, Format>:
        +n : Nat <- size(s)
        require(Nat.is_eq(Nat.mod(n, 8n), 0n))
        return Integer{signed, n}

def base(+s: String) -> Maybe<&2, Format>:
  +u = String.starts_with(s, "uint") && R.all(Char.is_digit, String.drop(s, 4n))
  +i = String.starts_with(s, "int") && R.all(Char.is_digit, String.drop(s, 3n))
  +b = String.starts_with(s, "bytes") && R.all(Char.is_digit, String.drop(s, 5n))
  Bool.pick(Maybe<&2, Format>, String.eq(s, "bool"), Some{Boolean{}},
    Bool.pick(Maybe<&2, Format>, String.eq(s, "address"), Some{Address{}},
    Bool.pick(Maybe<&2, Format>, String.eq(s, "string"), Some{Utf8{}},
    Bool.pick(Maybe<&2, Format>, String.eq(s, "bytes"), Some{Blob{}},
    Bool.pick(Maybe<&2, Format>, u || i || b, sized(b, i, String.drop(s, Bool.pick(Nat, b, 5n, Bool.pick(Nat, i, 3n, 4n)))),
    Bool.pick(Maybe<&2, Format>, identifier(s) && Bool.not(String.eq(s, "function") || String.eq(s, "byte") || String.eq(s, "fixed") || String.eq(s, "ufixed")), Some{Reference{s}}, None{}))))))

def custom(k: Maybe<&2, Format>) -> Bool:
  match k:
    case Some{Reference{_}}: True{}
    case _: False{}

def dimensions(xs: List<&2, String>, k: Format) -> Maybe<&2, Format>:
  match xs:
    case Nil{}: Some{k}
    case +s <> rest:
      do Maybe<&2, Format>:
        require(String.ends_with(s, "]"))
        n : Nat <- Bool.pick(Maybe<&2, Nat>, String.eq(s, "]"), Some{0n}, size(String.take(s, Nat.sub(String.length(s), 1n))))
        dimensions(rest, Items{n, k})

def parse(parts: List<&2, String>) -> Maybe<&2, Format>:
  match parts:
    case Nil{}: None{}
    case name <> +rest:
      do Maybe<&2, Format>:
        require(Nat.is_le(List.length(&2, String, rest), 7n))
        k : Format <- base(name)
        dimensions(rest, k)

def kind(s: String) -> Maybe<&2, Format>:
  parse(String.split(s, '['))

def name(d: Decl) -> String:
  Decl{n, _} = d
  n

def lookup(xs: Schema, +n: String) -> Maybe<&2, Decl>:
  match xs:
    case Nil{}: None{}
    case +d <> rest:
      Bool.pick(Unit -> Maybe<&2, Decl>, String.eq(name(d), n), _ => Some{d}, _ => lookup(rest, n))(Unit{})

def member(xs: Schema, n: String) -> Bool:
  Maybe.is_some(&2, Decl, lookup(xs, n))

def domain(allowed: Fields, xs: Fields) -> Bool:
  match allowed xs:
    case _ Nil{}: True{}
    case Nil{} _: False{}
    case Field{k, v} <> tail Field{+a, +b} <> +rest:
      domain(tail, Bool.pick(Fields, String.eq(a, k) && String.eq(b, v), rest, Field{a, b} <> rest))

def standard(d: Decl) -> Bool:
  match d:
    case Decl{_, Nil{}}: False{}
    case Decl{_, fields}:
      domain([Field{"name", "string"}, Field{"version", "string"}, Field{"chainId", "uint256"}, Field{"verifyingContract", "address"}, Field{"salt", "bytes32"}], fields)

# Each round resolves one more level. Never expand a shared child once per path.
type Resolved is Data:
  Resolved{decl: Decl, depth: Nat, refs: List<&2, String>}

def Table() -> Data:
  List<&2, Resolved>

def get(xs: Table, +n: String) -> Maybe<&2, Resolved>:
  match xs:
    case Nil{}: None{}
    case Resolved{+d, depth, refs} <> rest:
      Bool.pick(Unit -> Maybe<&2, Resolved>, String.eq(name(d), n), _ => Some{Resolved{d, depth, refs}}, _ => get(rest, n))(Unit{})

def merge(xs: List<&2, String>, +ys: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: ys
    case +x <> rest:
      merge(rest, Bool.pick(List<&2, String>, List.contains(~String, ~String.eq, ys, x), ys, x <> ys))

type Closure is Data:
  Closure{depth: Nat, refs: List<&2, String>}

def extend(r: Resolved, levels: Nat, n: String) -> Closure:
  Resolved{_, depth, refs} = r
  Closure{Nat.add(levels, depth), n <> refs}

def combine(c: Closure, acc: Closure) -> Closure:
  Closure{+n, names} = c
  Closure{+depth, refs} = acc
  Closure{Bool.pick(Nat, Nat.is_lt(depth, n), n, depth), merge(names, refs)}

def dependency(k: Format, table: Table, levels: Nat) -> Maybe<&2, Closure>:
  match k:
    case Items{_, child}: dependency(child, table, 1n+levels)
    case Reference{+n}:
      do Maybe<&2, Closure>:
        r : Resolved <- get(table, n)
        return extend(r, levels, n)
    case _: Some{Closure{levels, []}}

def dependencies(xs: Fields, +table: Table, acc: Closure) -> Maybe<&2, Closure>:
  match xs:
    case Nil{}:
      Closure{+depth, refs} = acc
      Bool.pick(Maybe<&2, Closure>, Nat.is_le(depth, 8n), Some{Closure{depth, refs}}, None{})
    case Field{_, t} <> rest:
      do Maybe<&2, Closure>:
        k : Format <- kind(t)
        c : Closure <- dependency(k, table, 1n)
        dependencies(rest, table, combine(c, acc))

def added(c: Maybe<&2, Closure>, d: Decl, table: Table) -> Table:
  match c:
    case None{}: table
    case Some{Closure{depth, refs}}: Resolved{d, depth, refs} <> table

def step(xs: Schema, +table: Table) -> Table:
  match xs:
    case Nil{}: table
    case Decl{+n, +fs} <> rest:
      step(rest, Bool.pick(Unit -> Table, Maybe.is_some(&2, Resolved, get(table, n)), _ => table, _ => added(dependencies(fs, table, Closure{1n, []}), Decl{n, fs}, table))(Unit{}))

def resolve(fuel: Nat, +xs: Schema, table: Table) -> Table:
  match fuel:
    case 0n: table
    case 1n+p: resolve(p, xs, step(xs, table))

def select(xs: Schema, +names: List<&2, String>) -> Schema:
  match xs:
    case Nil{}: []
    case +d <> rest:
      +tail = select(rest, names)
      Bool.pick(Schema, List.contains(~String, ~String.eq, names, name(d)), d <> tail, tail)

def schema(r: Resolved, sorted: Schema) -> Schema:
  Resolved{d, _, refs} = r
  d <> select(sorted, refs)
