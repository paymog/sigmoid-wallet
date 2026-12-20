import Base
import ./token.bend as T
import ./build-proof.bend as K
import ./PROOF.bend as Z
import bend-mathlib@0.8.0.0/nat.bend as N
import ./build.bend as B
import ../amount-word.bend as W
import ../amount-word-proof.bend as P
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def bytes(+n: Nat, +w: Word(W.width(n)), +acc: B.Bytes, +encoded: B.Bytes) -> Type:
  &xs: B.Bytes -> {List.length(&2, Nat, xs) == n : Nat} & {W.from_le(n, xs) == w : Word(W.width(n))} &
    {List.reverse(&2, Nat, encoded) == List.reverse.go(&2, Nat, acc, xs) : B.Bytes}

def cons(+n: Nat, +lo: Word(8n), +hi: Word(W.width(n)), +acc: B.Bytes, +encoded: B.Bytes,
    smaller: bytes(n, hi, Word.to_nat(8n, lo) <> acc, encoded)) ->
    bytes(1n+n, W.join(8n, W.width(n), lo, hi), acc, encoded):
  (+xs, (size, (inverse, rev))) = smaller
  +b = Word.to_nat(8n, lo)
  bits = L.word_to_nat_inj(8n, Int.Int.bits(8n, b), lo, P.bits(8n, b, L.word_to_nat_lt(8n, lo)))
  (b <> xs, (Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nat, xs), n, size),
    ((%bits : {W.from_le(1n+n, b <> xs) == W.join(8n, W.width(n), _, hi) : Word(W.width(1n+n))}
      %inverse : {W.from_le(1n+n, b <> xs) == W.join(8n, W.width(n), Int.Int.bits(8n, b), _) : Word(W.width(1n+n))}
      {==}), rev)))

def step(+n: Nat, +pair: W.Split<8n, W.width(n)>, +acc: B.Bytes, +w: Word(W.width(1n+n)),
    eq: {P.join.pair(8n, W.width(n), pair) == w : Word(W.width(1n+n))},
    k: @+hi: Word(W.width(n)) -> @+bs: B.Bytes -> bytes(n, hi, bs, W.octets(n, hi, bs))) ->
    bytes(1n+n, w, acc, W.octets.step(n, pair, acc, hi => bs => W.octets(n, hi, bs))):
  W.Pieces{+lo, +hi} = pair
  %eq : bytes(1n+n, _, acc, W.octets(n, hi, Word.to_nat(8n, lo) <> acc))
  cons(n, lo, hi, acc, W.octets(n, hi, Word.to_nat(8n, lo) <> acc), k(hi, Word.to_nat(8n, lo) <> acc))

def encode(+n: Nat, +w: Word(W.width(n)), +acc: B.Bytes) -> bytes(n, w, acc, W.octets(n, w, acc)):
  match n:
    case 0n:
      match w:
        case WNil{}: ([], ({==}, ({==}, {==})))
    case 1n+ +p:
      step(p, W.split(8n, W.width(p), w), acc, w, P.split(8n, W.width(p), w), +hi => +bs => encode(p, hi, bs))

def bounds(+n: Nat, +w: Word(W.width(n)), +le: B.Bytes, +xs: B.Bytes, +rev: {le == xs : B.Bytes}, size: {List.length(&2, Nat, xs) == n : Nat}, back: {W.from_le(n, xs) == w : Word(W.width(n))}) ->
    {List.length(&2, Nat, le) == n : Nat} & {W.from_le(n, le) == w : Word(W.width(n))}:
  ((%Equal.sym(B.Bytes, le, xs, rev) : {List.length(&2, Nat, _) == n : Nat}; size),
   (%Equal.sym(B.Bytes, le, xs, rev) : {W.from_le(n, _) == w : Word(W.width(n))}; back))

def exact(+n: Nat, +w: Word(W.width(n)), +encoded: B.Bytes, h: bytes(n, w, [], encoded)) ->
    {List.length(&2, Nat, List.reverse(&2, Nat, encoded)) == n : Nat} & {W.from_le(n, List.reverse(&2, Nat, encoded)) == w : Word(W.width(n))}:
  (+xs, (size, (back, rev))) = h
  bounds(n, w, List.reverse(&2, Nat, encoded), xs, rev, size, back)

law little_endian:
  for +n: Nat
  for +w: Word(W.width(n))
  {List.length(&2, Nat, List.reverse(&2, Nat, W.octets(n, w, []))) == n : Nat} &
    {W.from_le(n, List.reverse(&2, Nat, W.octets(n, w, []))) == w : Word(W.width(n))}

def little_endian(n, w):
  exact(n, w, W.octets(n, w, []), encode(n, w, []))

def each(n: Nat, P: B.Bytes -> Type) -> Type:
  match n:
    case 0n: P([])
    case 1n+p: @+h: Nat -> each(p, xs => P(h <> xs))

def fixed(+n: Nat, +xs: B.Bytes, -P: B.Bytes -> Type, size: {List.length(&2, Nat, xs) == n : Nat}, k: each(n, P)) -> P(xs):
  match n xs:
    case 0n Nil{}: k
    case 0n Con{h, rest}: Empty.absurd(P(h <> rest), N.succ_ne_zero(List.length(&2, Nat, rest))(size))
    case 1n+p Nil{}: Empty.absurd(P([]), N.zero_ne_succ(p)(size))
    case 1n+p Con{h, rest}: fixed(p, rest, ys => P(h <> ys), N.succ_inj(List.length(&2, Nat, rest), p, size), k(h))

def skip(+x: B.Bytes, +y: B.Bytes, +n: Nat) ->
    {List.drop(&2, Nat, List.append(&2, Nat, x, y), Nat.add(List.length(&2, Nat, x), n)) == List.drop(&2, Nat, y, n) : B.Bytes}:
  match x:
    case Nil{}: {==}
    case Con{_, rest}: skip(rest, y, n)

def key(+x: B.Bytes, +y: B.Bytes, +n: Nat, width: {List.length(&2, Nat, x) == 32n : Nat}) ->
    {T.key(List.append(&2, Nat, x, y), 32n+n) == T.key(y, n) : B.Bytes}:
  %width : {T.key(List.append(&2, Nat, x, y), Nat.add(_, n)) == T.key(y, n) : B.Bytes}
  Equal.cong(B.Bytes, B.Bytes, xs => List.take(&2, Nat, xs, 32n), List.drop(&2, Nat, List.append(&2, Nat, x, y), Nat.add(List.length(&2, Nat, x), n)), List.drop(&2, Nat, y, n), skip(x, y, n))

def first(+x: B.Bytes, +y: B.Bytes, width: {List.length(&2, Nat, x) == 32n : Nat}) ->
    {T.key(List.append(&2, Nat, x, y), 0n) == x : B.Bytes}:
  %Equal.sym(B.Bytes, List.drop(&2, Nat, List.append(&2, Nat, x, y), 0n), List.append(&2, Nat, x, y), Z.append.drop([], List.append(&2, Nat, x, y))) : {List.take(&2, Nat, _, 32n) == x : B.Bytes}
  K.take(x, y, width)
