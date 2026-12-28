import Base
import ./typed.bend as T
import ./typed-schema.bend as S
import ./typed-schema-proof.bend as D
import ../preimage.bend as P
import ../bitcoin/tx.bend as Tx

# Raw boundaries disappear. A hash is opaque and compared by its input; in
# particular a raw word and a Keccak output are not interchangeable here.
type Stream is Data:
  End{}
  Byte{n: Nat, rest: Stream}
  Hash{input: Stream, rest: Stream}

def push(b: T.Bytes, rest: Stream) -> Stream:
  match b:
    case Nil{}: rest
    case n <> tail: Byte{n, push(tail, rest)}

def flat(p: P.Preimage) -> Stream:
  match p:
    case P.End{}: End{}
    case P.Raw{b, tail}: push(b, flat(tail))
    case P.Hashed{x, tail}: Hash{flat(x), flat(tail)}

def inside(s: Stream) -> Stream:
  match s:
    case Hash{x, _}: x
    case _: End{}

def tail(s: Stream) -> Stream:
  match s:
    case Hash{_, t}: t
    case _: End{}

def bytes(s: Stream) -> T.Bytes:
  match s:
    case Byte{n, t}: n <> bytes(t)
    case _: []

def all(+b: T.Bytes) -> {bytes(push(b, End{})) == b : T.Bytes}:
  match b:
    case Nil{}: {==}
    case +x <> +xs:
      %all(xs) : {bytes(push(b, End{})) == x <> _ : T.Bytes}
      {==}

def take(n: Nat, s: Stream) -> T.Bytes:
  match n s:
    case 1n+p Byte{x, t}: x <> take(p, t)
    case _ _: []

def drop(n: Nat, s: Stream) -> Stream:
  match n s:
    case 1n+p Byte{_, t}: drop(p, t)
    case _ _: s

def taken(+xs: T.Bytes, +s: Stream) -> {take(Tx.len(xs), push(xs, s)) == xs : T.Bytes}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      %taken(rest, s) : {take(Tx.len(xs), push(xs, s)) == x <> _ : T.Bytes}
      {==}

def dropped(+xs: T.Bytes, +s: Stream) -> {drop(Tx.len(xs), push(xs, s)) == s : Stream}:
  match xs:
    case Nil{}: {==}
    case _ <> rest: dropped(rest, s)

def body(ds: S.Schema, s: Stream) -> Stream:
  match ds:
    case Nil{}: s
    case _ <> _: tail(s)

def body_back(+ds: S.Schema, +vs: T.Values) -> {body(ds, flat(T.header(ds, T.encode(vs)))) == flat(T.encode(vs)) : Stream}:
  match ds:
    case Nil{}: {==}
    case _ <> _: {==}

def Fits(depth: Nat, room: Nat, vs: T.Values, +c: T.Cursor, +env: T.Env) -> Type:
  match depth room vs:
    case _ _ T.Stop{}: Unit
    case 1n+p 1n+r T.Scalar{k, b, rest}:
      # Without the length premise, two adjacent words could trade a byte.
      {T.step(c, env) == T.Static{k} : T.Step} & {Tx.len(b) == 32n : Nat} & Fits(1n+p, r, rest, T.next(c), env)
    case 1n+p 1n+r T.Content{k, _, rest}:
      {T.step(c, env) == T.Dynamic{k} : T.Step} & Fits(1n+p, r, rest, T.next(c), env)
    case 1n+ +p 1n+r T.Group{k, ds, children, rest}:
      &child:T.Cursor -> {T.step(c, env) == T.Nested{k, ds, child} : T.Step} &
        Fits(p, 256n, children, child, env) & Fits(1n+p, r, rest, T.next(c), env)
    case _ _ _: Empty

def Ordered(r: T.Record) -> Type:
  T.Record{+ds, vs} = r
  D.Yes(T.clean_schema(ds)) & Fits(8n, 256n, vs, T.columns(ds), T.environment(ds))

def WellFormed(doc: T.Document) -> Type:
  T.Document{d, m} = doc
  Ordered(d) & Ordered(m)

def read_step(step: T.Step, +s: Stream, recur: T.Cursor -> Stream -> T.Values, next: Stream -> T.Values) -> T.Values:
  match step:
    case T.Invalid{}: T.Stop{}
    case T.Static{k}: T.Scalar{k, take(32n, s), next(drop(32n, s))}
    case T.Dynamic{k}: T.Content{k, bytes(inside(s)), next(tail(s))}
    case T.Nested{k, +ds, child}: T.Group{k, ds, recur(child, body(ds, inside(s))), next(tail(s))}

def read(depth: Nat, room: Nat, +s: Stream, +c: T.Cursor, +env: T.Env) -> T.Values:
  match depth room s:
    case 1n+ +p 1n+r Byte{+x, +t}:
      read_step(T.step(c, env), Byte{x, t}, child => b => read(p, 256n, b, child, env), b => read(1n+p, r, b, T.next(c), env))
    case 1n+ +p 1n+r Hash{+x, +t}:
      read_step(T.step(c, env), Hash{x, t}, child => b => read(p, 256n, b, child, env), b => read(1n+p, r, b, T.next(c), env))
    case _ _ _: T.Stop{}

def nonzero(n: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+_: Empty

def zero_clash(e: {0n == 32n : Nat}) -> Empty:
  %e : nonzero(_)
  Unit{}

def static(+p: Nat, +r: Nat, +c: T.Cursor, +env: T.Env, +k: S.Format, +b: T.Bytes, +vs: T.Values,
  step: {T.step(c, env) == T.Static{k} : T.Step}, +size: {Tx.len(b) == 32n : Nat},
  ih: {read(1n+p, r, flat(T.encode(vs)), T.next(c), env) == vs : T.Values}) ->
  {read(1n+p, 1n+r, push(b, flat(T.encode(vs))), c, env) == T.Scalar{k, b, vs} : T.Values}:
  match b:
    case Nil{}:
      Empty.absurd({read(1n+p, 1n+r, push(b, flat(T.encode(vs))), c, env) == T.Scalar{k, b, vs} : T.Values}, zero_clash(size))
    case _ <> _:
      +s = flat(T.encode(vs))
      +data = push(b, s)
      %Equal.sym(T.Step, T.step(c, env), T.Static{k}, step) : {read_step(_, data, child => z => read(p, 256n, z, child, env), z => read(1n+p, r, z, T.next(c), env)) == T.Scalar{k, b, vs} : T.Values}
      %size : {T.Scalar{k, take(_, data), read(1n+p, r, drop(32n, data), T.next(c), env)} == T.Scalar{k, b, vs} : T.Values}
      %size : {T.Scalar{k, take(Tx.len(b), data), read(1n+p, r, drop(_, data), T.next(c), env)} == T.Scalar{k, b, vs} : T.Values}
      %taken(b, s) : {T.Scalar{k, take(Tx.len(b), data), read(1n+p, r, drop(Tx.len(b), data), T.next(c), env)} == T.Scalar{k, _, vs} : T.Values}
      %ih : {T.Scalar{k, take(Tx.len(b), data), read(1n+p, r, drop(Tx.len(b), data), T.next(c), env)} == T.Scalar{k, take(Tx.len(b), data), _} : T.Values}
      %dropped(b, s) : {T.Scalar{k, take(Tx.len(b), data), read(1n+p, r, drop(Tx.len(b), data), T.next(c), env)} == T.Scalar{k, take(Tx.len(b), data), read(1n+p, r, _, T.next(c), env)} : T.Values}
      {==}

def back(+depth: Nat, +room: Nat, +vs: T.Values, +c: T.Cursor, +env: T.Env, h: Fits(depth, room, vs, c, env)) ->
  {read(depth, room, flat(T.encode(vs)), c, env) == vs : T.Values}:
  match depth room vs:
    case 1n+ +p 1n+ +r T.Scalar{+k, +b, +rest}:
      (step, (size, tail_ok)) = h
      static(p, r, c, env, k, b, rest, step, size, back(1n+p, r, rest, T.next(c), env, tail_ok))
    case 1n+ +p 1n+ +r T.Content{+k, +b, +rest}:
      (step, tail_ok) = h
      +s = flat(T.encode(vs))
      %Equal.sym(T.Step, T.step(c, env), T.Dynamic{k}, step) : {read_step(_, s, child => z => read(p, 256n, z, child, env), z => read(1n+p, r, z, T.next(c), env)) == vs : T.Values}
      %all(b) : {T.Content{k, bytes(inside(s)), read(1n+p, r, tail(s), T.next(c), env)} == T.Content{k, _, rest} : T.Values}
      %back(1n+p, r, rest, T.next(c), env, tail_ok) : {T.Content{k, bytes(inside(s)), read(1n+p, r, tail(s), T.next(c), env)} == T.Content{k, bytes(inside(s)), _} : T.Values}
      {==}
    case 1n+ +p 1n+ +r T.Group{+k, +ds, +children, +rest}:
      (+child, (step, (inside_ok, tail_ok))) = h
      +s = flat(T.encode(vs))
      +ys = read(p, 256n, body(ds, inside(s)), child, env)
      +zs = read(1n+p, r, tail(s), T.next(c), env)
      %Equal.sym(T.Step, T.step(c, env), T.Nested{k, ds, child}, step) : {read_step(_, s, ch => z => read(p, 256n, z, ch, env), z => read(1n+p, r, z, T.next(c), env)) == vs : T.Values}
      %back(1n+p, r, rest, T.next(c), env, tail_ok) : {T.Group{k, ds, ys, zs} == T.Group{k, ds, children, _} : T.Values}
      %back(p, 256n, children, child, env, inside_ok) : {T.Group{k, ds, ys, zs} == T.Group{k, ds, _, zs} : T.Values}
      %body_back(ds, children) : {T.Group{k, ds, ys, zs} == T.Group{k, ds, read(p, 256n, _, child, env), zs} : T.Values}
      {==}
    case 1n+_ 1n+_ T.Stop{}: {==}
    case 1n+_ 0n T.Stop{}: {==}
    case 0n _ T.Stop{}: {==}
    case 1n+_ 0n T.Scalar{_, _, _}: match h:
    case 1n+_ 0n T.Content{_, _, _}: match h:
    case 1n+_ 0n T.Group{_, _, _, _}: match h:
    case 0n _ T.Scalar{_, _, _}: match h:
    case 0n _ T.Content{_, _, _}: match h:
    case 0n _ T.Group{_, _, _, _}: match h:

def schema(+a: S.Schema, +b: S.Schema, ca: D.Yes(T.clean_schema(a)), cb: D.Yes(T.clean_schema(b)),
  eq: {bytes(push(T.definitions(a), End{})) == bytes(push(T.definitions(b), End{})) : T.Bytes}) -> {a == b : S.Schema}:
  +x = T.definitions(a)
  +y = T.definitions(b)
  D.schema_binding(a, b, ca, cb, Equal.trans(T.Bytes, x, bytes(push(x, End{})), y,
    Equal.sym(T.Bytes, bytes(push(x, End{})), x, all(x)), Equal.trans(T.Bytes, bytes(push(x, End{})), bytes(push(y, End{})), y, eq, all(y))))

def recover(+ds: S.Schema, s: Stream) -> T.Values:
  read(8n, 256n, s, T.columns(ds), T.environment(ds))

def records(+x: T.Record, +y: T.Record, hx: Ordered(x), hy: Ordered(y), +same: {flat(T.record(x)) == flat(T.record(y)) : Stream}) -> {x == y : T.Record}:
  T.Record{+a, +v} = x
  T.Record{+b, +w} = y
  (ca, va) = hx
  (cb, vb) = hy
  +p = flat(T.record(x))
  +q = flat(T.record(y))
  +names = schema(a, b, ca, cb, Equal.cong(Stream, T.Bytes, z => bytes(inside(z)), p, q, same))
  %back(8n, 256n, v, T.columns(a), T.environment(a), va) : {T.Record{a, _} == y : T.Record}
  %back(8n, 256n, w, T.columns(b), T.environment(b), vb) : {T.Record{a, recover(a, tail(p))} == T.Record{b, _} : T.Record}
  %names : {T.Record{a, recover(a, tail(p))} == T.Record{_, recover(b, tail(q))} : T.Record}
  %names : {T.Record{a, recover(a, tail(p))} == T.Record{a, recover(_, tail(q))} : T.Record}
  %same : {T.Record{a, recover(a, tail(p))} == T.Record{a, recover(a, tail(_))} : T.Record}
  {==}

# Empty arrays and bytes vs string: values alone do not identify a declaration.
law binding:
  for +a: T.Document
  for +b: T.Document
  for left: WellFormed(a)
  for right: WellFormed(b)
  for +same: {flat(T.signing(a)) == flat(T.signing(b)) : Stream}
  {a == b : T.Document}

def binding(a, b, left, right, same):
  T.Document{+d, +m} = a
  T.Document{+e, +n} = b
  (hd, hm) = left
  (he, hn) = right
  +x = flat(T.signing(a))
  +y = flat(T.signing(b))
  domain = records(d, e, hd, he, Equal.cong(Stream, Stream, z => inside(drop(2n, z)), x, y, same))
  message = records(m, n, hm, hn, Equal.cong(Stream, Stream, z => inside(tail(drop(2n, z))), x, y, same))
  %domain : {a == T.Document{_, n} : T.Document}
  %message : {a == T.Document{d, _} : T.Document}
  {==}
