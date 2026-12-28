import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./octets-proof.bend as E
import ./build.bend as B
import ./message.bend as M

import ./instruction-proof.bend as Proof
import ./returned-proof.bend as R
import ../bitcoin/bip32.bend as Bip

def sys() -> B.Bytes: List.replicate(Nat, 32n, 0n)

def table(payer: B.Bytes, keys: B.Keys, programs: B.Keys) -> B.Keys:
  payer <> List.append(&2, B.Bytes, keys, sys() <> programs)

def widths(rows: B.Rows) -> Type:
  match rows:
    case Nil{}: Unit
    case M.Transfer{_, le} <> rest: {List.length(&2, Nat, le) == 8n : Nat} & widths(rest)

def found(key: B.Bytes, keys: B.Keys) -> Type:
  match keys:
    case Nil{}: Empty
    case k <> tail: {k == key : B.Bytes} | found(key, tail)

def place(+key: B.Bytes, +k: B.Bytes, +tail: B.Keys, +same: Bool, +lt: Bool, e: {M.same(key, k) == same : Bool}, ih: found(key, B.insert(key, tail))) ->
  found(key, Bool.pick(Unit -> B.Keys, same, _ => k <> tail, _ => Bool.pick(Unit -> B.Keys, lt, _ => key <> k <> tail, _ => k <> B.insert(key, tail))(Unit{}))(Unit{})):
  match same lt:
    case True{} _: Inl{Equal.sym(B.Bytes, key, k, Proof.lists.equal(key, k, e))}
    case False{} True{}: Inl{{==}}
    case False{} False{}: Inr{ih}

def inserted(+key: B.Bytes, +keys: B.Keys) -> found(key, B.insert(key, keys)):
  match keys:
    case Nil{}: Inl{{==}}
    case +k <> +tail: place(key, k, tail, M.same(key, k), Bip.lt.be(key, k), {==}, inserted(key, tail))

def preserve(+new: B.Bytes, +key: B.Bytes, +k: B.Bytes, +tail: B.Keys, same: Bool, lt: Bool, h: found(key, k <> tail), ih: found(key, tail) -> found(key, B.insert(new, tail))) ->
  found(key, Bool.pick(Unit -> B.Keys, same, _ => k <> tail, _ => Bool.pick(Unit -> B.Keys, lt, _ => new <> k <> tail, _ => k <> B.insert(new, tail))(Unit{}))(Unit{})):
  match same lt:
    case True{} _: h
    case False{} True{}: Inr{h}
    case False{} False{}:
      match h:
        case Inl{e}: Inl{e}
        case Inr{t}: Inr{ih(t)}

def keep(+new: B.Bytes, +key: B.Bytes, +keys: B.Keys, h: found(key, keys)) -> found(key, B.insert(new, keys)):
  match keys:
    case Nil{}:
      match h:
    case +k <> +tail: preserve(new, key, k, tail, M.same(new, k), Bip.lt.be(new, k), h, t => keep(new, key, tail, t))

def included(rows: B.Rows, keys: B.Keys) -> Type:
  match rows:
    case Nil{}: Unit
    case M.Transfer{key, _} <> tail: found(key, keys) & included(tail, keys)

def retain(+new: B.Bytes, +rows: B.Rows, +keys: B.Keys, h: included(rows, keys)) -> included(rows, B.insert(new, keys)):
  match rows:
    case Nil{}: Unit{}
    case M.Transfer{key, _} <> tail:
      (here, rest) = h
      (keep(new, key, keys, here), retain(new, tail, keys, rest))

def all(+rows: B.Rows) -> included(rows, B.recipients(rows)):
  match rows:
    case Nil{}: Unit{}
    case M.Transfer{+key, _} <> +tail:
      (inserted(key, B.recipients(tail)), retain(key, tail, B.recipients(tail), all(tail)))

def located(+payer: B.Bytes, +keys: B.Keys, +programs: B.Keys, +key: B.Bytes, +i: Nat) -> Type:
  {Nat.is_lt(i, 1n+List.length(&2, B.Bytes, keys)) == True{} : Bool} &
  {List.get(&2, B.Bytes, table(payer, keys, programs), i) == Some{key} : Maybe<&2, B.Bytes>}

def impossible(-A: Type, no: {True{} == False{} : Bool}) -> A:
  %no : Bool.pick(Type, _, Unit, A)
  Unit{}

def seek(+payer: B.Bytes, +k: B.Bytes, +tail: B.Keys, +programs: B.Keys, +key: B.Bytes, +same: Bool, e: {M.same(k, key) == same : Bool},
    h: found(key, k <> tail), ih: found(key, tail) -> located(k, tail, programs, key, B.index(tail, key))) ->
    located(payer, k <> tail, programs, key, Bool.pick(Unit -> Nat, same, _ => 1n, _ => 1n+B.index(tail, key))(Unit{})):
  match same:
    case True{}:
      ({==}, Equal.cong(B.Bytes, Maybe<&2, B.Bytes>, a => Some{a}, k, key, Proof.lists.equal(k, key, e)))
    case False{}:
      match h:
        case Inr{rest}: ih(rest)
        case Inl{equal}:
          impossible(located(payer, k <> tail, programs, key, 1n+B.index(tail, key)), Equal.trans(Bool, True{}, M.same(k, key), False{}, Equal.sym(Bool, M.same(k, key), True{}, (%equal : {M.same(k, _) == True{} : Bool}; R.refl(k))), e))

def locate(+keys: B.Keys, +payer: B.Bytes, +programs: B.Keys, +key: B.Bytes, h: found(key, keys)) -> located(payer, keys, programs, key, B.index(keys, key)):
  match keys:
    case Nil{}:
      match h:
    case +k <> +tail:
      seek(payer, k, tail, programs, key, M.same(k, key), {==}, h, t => locate(tail, k, programs, key, t))

def program(+keys: B.Keys, +payer: B.Bytes, +programs: B.Keys) ->
  {List.get(&2, B.Bytes, table(payer, keys, programs), 1n+List.length(&2, B.Bytes, keys)) == Some{sys()} : Maybe<&2, B.Bytes>}:
  match keys:
    case Nil{}: {==}
    case k <> tail: program(tail, k, programs)

def resolve(+payer: B.Bytes, +keys: B.Keys, +programs: B.Keys, +key: B.Bytes, +i: Nat, ok: located(payer, keys, programs, key, i)) ->
  {M.resolve(table(payer, keys, programs), 1n+List.length(&2, B.Bytes, keys), 1n+List.length(&2, B.Bytes, keys), i) == Done{key} : Result<&2, &2, String, B.Bytes>}:
  (bound, get) = ok
  +n : Nat = 1n+List.length(&2, B.Bytes, keys)
  +ks = table(payer, keys, programs)
  %Equal.sym(Bool, Nat.is_le(n, n), True{}, N.le_refl(n)) : {M.resolve.readonly(_, List.get(&2, B.Bytes, ks, n), ks, n, i) == Done{key} : Result<&2, &2, String, B.Bytes>}
  %Equal.sym(Maybe<&2, B.Bytes>, List.get(&2, B.Bytes, ks, n), Some{sys()}, program(keys, payer, programs)) : {M.resolve.readonly(True{}, _, ks, n, i) == Done{key} : Result<&2, &2, String, B.Bytes>}
  %Equal.sym(Bool, Nat.is_lt(i, n), True{}, bound) : {M.resolve.destination(_, List.get(&2, B.Bytes, ks, i)) == Done{key} : Result<&2, &2, String, B.Bytes>}
  %Equal.sym(Maybe<&2, B.Bytes>, List.get(&2, B.Bytes, ks, i), Some{key}, get) : {M.resolve.destination(True{}, _) == Done{key} : Result<&2, &2, String, B.Bytes>}
  {==}

def exact(+rows: B.Rows, +keys: B.Keys, +payer: B.Bytes, +programs: B.Keys) -> Type:
  +n : Nat = 1n+List.length(&2, B.Bytes, keys)
  {M.instructions(List.length(&2, M.Transfer, rows), B.transfers(rows, keys, n, []), table(payer, keys, programs), n, False{}) == Done{rows} : Result<&2, &2, String, B.Rows>}

# Repeated recipients share an index, not a transfer instruction.
law instructions:
  for +rows: B.Rows
  for +payer: B.Bytes
  for +programs: B.Keys
  for sizes: widths(rows)
  exact(rows, B.recipients(rows), payer, programs)

def step(+key: B.Bytes, +le: B.Bytes, +rest: B.Rows, +keys: B.Keys, +payer: B.Bytes, +programs: B.Keys,
    ok: found(key, keys), ih: exact(rest, keys, payer, programs), size: {List.length(&2, Nat, le) == 8n : Nat}) ->
    exact(M.Transfer{key, le} <> rest, keys, payer, programs):
  +n : Nat = 1n+List.length(&2, B.Bytes, keys)
  +ks = table(payer, keys, programs)
  +i = B.index(keys, key)
  +r = M.instructions(List.length(&2, M.Transfer, rest), B.transfers(rest, keys, n, []), ks, n, False{})
  E.fixed(8n, le, xs => exact(M.Transfer{key, xs} <> rest, keys, payer, programs), size, +a => +b => +c => +d => +e => +f => +g => +h =>
    (%Equal.sym(Result<&2, &2, String, B.Bytes>, M.resolve(ks, n, n, i), Done{key}, resolve(payer, keys, programs, key, i, locate(keys, payer, programs, key, ok))) :
      {Result.bind(&2, &2, String, B.Bytes, B.Rows, _, dest => M.prepend(M.Transfer{dest, [a,b,c,d,e,f,g,h]}, r)) == Done{M.Transfer{key, [a,b,c,d,e,f,g,h]} <> rest} : Result<&2, &2, String, B.Rows>}
    Equal.cong(Result<&2, &2, String, B.Rows>, Result<&2, &2, String, B.Rows>, t => M.prepend(M.Transfer{key, [a,b,c,d,e,f,g,h]}, t), r, Done{rest}, ih)))

def decode(+rows: B.Rows, +keys: B.Keys, +payer: B.Bytes, +programs: B.Keys, sizes: widths(rows), ok: included(rows, keys)) -> exact(rows, keys, payer, programs):
  match rows:
    case Nil{}: {==}
    case M.Transfer{key, le} <> +rest:
      (size, later) = sizes
      (here, next) = ok
      step(key, le, rest, keys, payer, programs, here, decode(rest, keys, payer, programs, later, next), size)

def instructions(rows, payer, programs, sizes):
  decode(rows, B.recipients(rows), payer, programs, sizes, all(rows))
