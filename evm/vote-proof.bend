import Base
import ./vote.bend as V
import ./typed.bend as T
import ./typed-schema.bend as S
import ./intent.bend as I
import ../wallet/evm-auth-proof.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as Str
import bend-mathlib@0.8.0.0/nat.bend as N

# A matching governor does not rescue Permit, a swapped field or a high chain byte.
law exact:
  for +doc: T.Document
  for +net: I.Network
  for +governor: T.Bytes
  for +signer: T.Bytes
  for +vote: V.Vote
  ({V.decide(doc, net, governor, signer) == Some{vote} : V.Decision} ->
    {doc == V.ballot(net, governor, signer, vote) : T.Document} & {V.valid(governor, signer, vote) == True{} : Bool}) &
  ({V.valid(governor, signer, vote) == True{} : Bool} ->
    {V.decide(V.ballot(net, governor, signer, vote), net, governor, signer) == Some{vote} : V.Decision})

def yes(b: Bool) -> Data:
  {b == True{} : Bool}

def both(+a: Bool, +b: Bool, x: yes(a), y: yes(b)) -> yes(a && b):
  %Equal.sym(Bool, a, True{}, x) : yes(Bool.and(_, b))
  y

def fields(+a: S.Fields, +b: S.Fields, +ok: yes(V.fields(a, b))) -> {a == b : S.Fields}:
  match a b:
    case Nil{} Nil{}: {==}
    case Con{S.Field{n, t}, xs} Con{S.Field{m, u}, ys}:
      +p = String.eq(n, m)
      +q = String.eq(t, u)
      +r = V.fields(xs, ys)
      +h = B.eq_true_of_and_right(p, q && r, ok)
      %Str.eq_of_eq_true(n, m, B.eq_true_of_and_left(p, q && r, ok)) : {a == (S.Field{_, u} <> ys) : S.Fields}
      %Str.eq_of_eq_true(t, u, B.eq_true_of_and_left(q, r, h)) : {a == (S.Field{n, _} <> ys) : S.Fields}
      %fields(xs, ys, B.eq_true_of_and_right(q, r, h)) : {a == (S.Field{n, t} <> _) : S.Fields}
      {==}
    case Nil{} Con{_, _}: Empty.absurd({a == b : S.Fields}, B.false_ne_true()(ok))
    case Con{S.Field{_, _}, _} Nil{}: Empty.absurd({a == b : S.Fields}, B.false_ne_true()(ok))

def schema(+a: S.Schema, +b: S.Schema, +ok: yes(V.schema(a, b))) -> {a == b : S.Schema}:
  match a b:
    case Con{S.Decl{n, xs}, Nil{}} Con{S.Decl{m, ys}, Nil{}}:
      +p = String.eq(n, m)
      +q = V.fields(xs, ys)
      %Str.eq_of_eq_true(n, m, B.eq_true_of_and_left(p, q, ok)) : {a == [S.Decl{_, ys}] : S.Schema}
      %fields(xs, ys, B.eq_true_of_and_right(p, q, ok)) : {a == [S.Decl{n, _}] : S.Schema}
      {==}
    case Nil{} _: Empty.absurd({a == b : S.Schema}, B.false_ne_true()(ok))
    case Con{S.Decl{_, _}, Con{_, _}} _: Empty.absurd({a == b : S.Schema}, B.false_ne_true()(ok))
    case Con{S.Decl{_, _}, Nil{}} Nil{}: Empty.absurd({a == b : S.Schema}, B.false_ne_true()(ok))
    case Con{S.Decl{_, _}, Nil{}} Con{S.Decl{_, _}, Con{_, _}}: Empty.absurd({a == b : S.Schema}, B.false_ne_true()(ok))

def values(+a: T.Values, +b: T.Values, +ok: yes(V.values(a, b))) -> {a == b : T.Values}:
  match a b:
    case T.Stop{} T.Stop{}: {==}
    case T.Content{S.Utf8{}, x, xs} T.Content{S.Utf8{}, y, ys}:
      +p = I.equal_bytes(x, y)
      +q = V.values(xs, ys)
      %A.exact(x, y, B.eq_true_of_and_left(p, q, ok)) : {a == T.Content{S.Utf8{}, _, ys} : T.Values}
      %values(xs, ys, B.eq_true_of_and_right(p, q, ok)) : {a == T.Content{S.Utf8{}, x, _} : T.Values}
      {==}
    case T.Scalar{S.Address{}, x, xs} T.Scalar{S.Address{}, y, ys}:
      +p = I.equal_bytes(x, y)
      +q = V.values(xs, ys)
      %A.exact(x, y, B.eq_true_of_and_left(p, q, ok)) : {a == T.Scalar{S.Address{}, _, ys} : T.Values}
      %values(xs, ys, B.eq_true_of_and_right(p, q, ok)) : {a == T.Scalar{S.Address{}, x, _} : T.Values}
      {==}
    case T.Scalar{S.Integer{False{}, n}, x, xs} T.Scalar{S.Integer{False{}, m}, y, ys}:
      +p = Nat.is_eq(n, m)
      +q = I.equal_bytes(x, y)
      +r = V.values(xs, ys)
      +h = B.eq_true_of_and_right(p, q && r, ok)
      %N.eq_of_is_eq(n, m, B.eq_true_of_and_left(p, q && r, ok)) : {a == T.Scalar{S.Integer{False{}, _}, y, ys} : T.Values}
      %A.exact(x, y, B.eq_true_of_and_left(q, r, h)) : {a == T.Scalar{S.Integer{False{}, n}, _, ys} : T.Values}
      %values(xs, ys, B.eq_true_of_and_right(q, r, h)) : {a == T.Scalar{S.Integer{False{}, n}, x, _} : T.Values}
      {==}
    case T.Stop{} T.Scalar{_, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Stop{} T.Content{_, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Stop{} T.Group{_, _, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Boolean{}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Stop{}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Content{_, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Group{_, _, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Boolean{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Integer{False{}, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Integer{True{}, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Fixed{_}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Blob{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Utf8{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Reference{_}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Address{}, _, _} T.Scalar{S.Items{_, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Stop{}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Content{_, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Group{_, _, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Boolean{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Address{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Integer{True{}, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Fixed{_}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Blob{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Utf8{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Reference{_}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{False{}, _}, _, _} T.Scalar{S.Items{_, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Integer{True{}, _}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Fixed{_}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Blob{}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Utf8{}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Reference{_}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Scalar{S.Items{_, _}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Boolean{}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Address{}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Integer{False{}, _}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Integer{True{}, _}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Fixed{_}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Blob{}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Stop{}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Scalar{_, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Group{_, _, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Boolean{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Address{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Integer{False{}, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Integer{True{}, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Fixed{_}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Blob{}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Reference{_}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Utf8{}, _, _} T.Content{S.Items{_, _}, _, _}: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Reference{_}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Content{S.Items{_, _}, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))
    case T.Group{_, _, _, _} _: Empty.absurd({a == b : T.Values}, B.false_ne_true()(ok))

def record(+a: T.Record, +b: T.Record, +ok: yes(V.record(a, b))) -> {a == b : T.Record}:
  T.Record{ds, xs} = a
  T.Record{ms, ys} = b
  +p = V.schema(ds, ms)
  +q = V.values(xs, ys)
  %schema(ds, ms, B.eq_true_of_and_left(p, q, ok)) : {a == T.Record{_, ys} : T.Record}
  %values(xs, ys, B.eq_true_of_and_right(p, q, ok)) : {a == T.Record{ds, _} : T.Record}
  {==}

def matches(+a: T.Document, +b: T.Document, +ok: yes(V.matches(a, b))) -> {a == b : T.Document}:
  T.Document{d, m} = a
  T.Document{e, n} = b
  +p = V.record(d, e)
  +q = V.record(m, n)
  %record(d, e, B.eq_true_of_and_left(p, q, ok)) : {a == T.Document{_, n} : T.Document}
  %record(m, n, B.eq_true_of_and_right(p, q, ok)) : {a == T.Document{d, _} : T.Document}
  {==}

def on_some(-v: V.Vote, m: V.Decision) -> Type:
  match m:
    case None{}: Empty
    case Some{x}: {x == v : V.Vote}

def accepted(+v: V.Vote, +x: V.Vote, +ok: Bool, h: {V.accept(ok, x) == Some{v} : V.Decision}) -> {x == v : V.Vote} & yes(ok):
  match ok:
    case False{}: Empty.absurd({x == v : V.Vote} & yes(False{}), (%Equal.sym(V.Decision, None{}, Some{v}, h) : on_some(v, _); {==}))
    case True{}: ((%Equal.sym(V.Decision, Some{x}, Some{v}, h) : on_some(v, _); {==}), {==})

def checked(+d: T.Document, +i: I.Network, +g: T.Bytes, +s: T.Bytes, +v: V.Vote, +x: V.Vote,
    proof: {x == v : V.Vote} & yes(V.matches(d, V.ballot(i, g, s, x)) && V.valid(g, s, x))) ->
    {d == V.ballot(i, g, s, v) : T.Document} & yes(V.valid(g, s, v)):
  (eq, +ok) = proof
  +doc = V.ballot(i, g, s, x)
  +p = V.matches(d, doc)
  +q = V.valid(g, s, x)
  %eq : {d == V.ballot(i, g, s, _) : T.Document} & yes(V.valid(g, s, _))
  (matches(d, doc, B.eq_true_of_and_left(p, q, ok)), B.eq_true_of_and_right(p, q, ok))

def sound(+m: V.Decision, +d: T.Document, +i: I.Network, +g: T.Bytes, +s: T.Bytes, +v: V.Vote,
    h: {V.check(m, d, i, g, s) == Some{v} : V.Decision}) -> {d == V.ballot(i, g, s, v) : T.Document} & yes(V.valid(g, s, v)):
  match m:
    case None{}: Empty.absurd({d == V.ballot(i, g, s, v) : T.Document} & yes(V.valid(g, s, v)), (%Equal.sym(V.Decision, None{}, Some{v}, h) : on_some(v, _); {==}))
    case Some{x}:
      +doc = V.ballot(i, g, s, x)
      +p = V.matches(d, doc)
      +q = V.valid(g, s, x)
      checked(d, i, g, s, v, x, accepted(v, x, p && q, h))

def extract(+i: I.Network, +g: T.Bytes, +s: T.Bytes, +v: V.Vote) -> {V.candidate(V.ballot(i, g, s, v)) == Some{v} : V.Decision}:
  match v:
    case V.Vote{_, _, _, V.Against{}, None{}}: {==}
    case V.Vote{_, _, _, V.For{}, None{}}: {==}
    case V.Vote{_, _, _, V.Abstain{}, None{}}: {==}
    case V.Vote{_, _, _, V.Against{}, Some{_}}: {==}
    case V.Vote{_, _, _, V.For{}, Some{_}}: {==}
    case V.Vote{_, _, _, V.Abstain{}, Some{_}}: {==}

def same(+x: T.Bytes) -> Bool:
  I.equal_bytes(x, x)

def replay(+s: T.Bytes, +n: Maybe<&2, T.Bytes>) -> yes(V.values(V.replay(s, n), V.replay(s, n))):
  match n:
    case None{}: {==}
    case Some{x}: both(same(V.pad(s)), same(x) && True{}, A.refl(V.pad(s)), both(same(x), True{}, A.refl(x), {==}))

def extra(+n: Maybe<&2, T.Bytes>) -> yes(V.fields(V.extra(n), V.extra(n))):
  match n:
    case None{}: {==}
    case Some{_}: {==}

def canonical(+i: I.Network, +g: T.Bytes, +s: T.Bytes, +v: V.Vote) -> yes(V.matches(V.ballot(i, g, s, v), V.ballot(i, g, s, v))):
  V.Vote{a, b, id, c, n} = v
  +chain = V.pad(I.chain(i))
  +gov = V.pad(g)
  +last = same(gov) && True{}
  +domain = same(a) && (same(b) && (same(chain) && last))
  +choice = V.support(c)
  +r = V.values(V.replay(s, n), V.replay(s, n))
  +suffix = V.fields(V.extra(n), V.extra(n))
  both(domain, suffix && (same(id) && (same(choice) && r)),
    both(same(a), same(b) && (same(chain) && last), A.refl(a),
      both(same(b), same(chain) && last, A.refl(b), both(same(chain), last, A.refl(chain), both(same(gov), True{}, A.refl(gov), {==})))),
    both(suffix, same(id) && (same(choice) && r), extra(n),
      both(same(id), same(choice) && r, A.refl(id), both(same(choice), r, A.refl(choice), replay(s, n)))))

def complete(+i: I.Network, +g: T.Bytes, +s: T.Bytes, +v: V.Vote, ok: yes(V.valid(g, s, v))) ->
    {V.decide(V.ballot(i, g, s, v), i, g, s) == Some{v} : V.Decision}:
  +d = V.ballot(i, g, s, v)
  %Equal.sym(V.Decision, V.candidate(d), Some{v}, extract(i, g, s, v)) : {V.check(_, d, i, g, s) == Some{v} : V.Decision}
  +p = V.matches(d, d)
  +q = V.valid(g, s, v)
  %Equal.sym(Bool, p && q, True{}, both(p, q, canonical(i, g, s, v), ok)) : {V.accept(_, v) == Some{v} : V.Decision}
  {==}

def exact(doc, net, governor, signer, vote):
  (sound(V.candidate(doc), doc, net, governor, signer, vote), complete(net, governor, signer, vote))
