import Base
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./LAWS.bend as Laws
import ./tx.bend as Btc
import ./sighash.bend as Sig
import ./psbt.bend as Psbt
import ./address.bend as Addr
import ./bip39.bend as Bip39
import ./bip32.bend as Bip32
import bend-mathlib@0.8.0.0/string.bend as MStr
import bend-kit-bech32@0.1.0.2/bech32.bend as B32
import bend-kit-bech32@0.1.0.2/LAWS.bend as B32L
import bend-kit-bech32@0.1.0.2/PROOF.bend as B32P
import bend-kit-base58@0.1.0.1/base58.bend as B58
import bend-kit-base58@0.1.0.1/LAWS.bend as B58L
import bend-kit-base58@0.1.0.1/PROOF.bend as B58P

def disc(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def no(+h: {False{} == True{} : Bool}) -> Empty:
  %h : disc(_)
  Unit{}

def no2(+h: {True{} == False{} : Bool}) -> Empty:
  no(Equal.sym(Bool, True{}, False{}, h))

def IsSome(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{+x}:
      Unit

def none_some(-A: Data, +x: A, +e: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  %Equal.sym(Maybe<&2, A>, None{}, Some{x}, e) : IsSome(A, _)
  Unit{}

def unsome(-A: Data, +d: A, m: Maybe<&2, A>) -> A:
  match m:
    case None{}:
      d
    case Some{+x}:
      x

def some_inj(-A: Data, +d: A, +a: A, +b: A, +e: {Some{a} == Some{b} : Maybe<&2, A>}) -> {a == b : A}:
  Equal.cong(Maybe<&2, A>, A, m => unsome(A, d, m), Some{a}, Some{b}, e)

def got_v(-A: Data, +d: A, g: Btc.Got<A>) -> A:
  match g:
    case Btc.Got{+v, +r}:
      v

def got_r(-A: Data, g: Btc.Got<A>) -> List<&2, Nat>:
  match g:
    case Btc.Got{+v, +r}:
      r

# Equal parse results have equal values and equal rests.
def got_val(-A: Data, +d: A, +a: A, +r: List<&2, Nat>, +b: A, +s: List<&2, Nat>,
  +e: {Some{Btc.Got{a, r}} == Some{Btc.Got{b, s}} : Maybe<&2, Btc.Got<A>>}) -> {a == b : A}:
  Equal.cong(Btc.Got<A>, A, g => got_v(A, d, g), Btc.Got{a, r}, Btc.Got{b, s}, some_inj(Btc.Got<A>, Btc.Got{d, Nil{}}, Btc.Got{a, r}, Btc.Got{b, s}, e))

def got_rest(-A: Data, +d: A, +a: A, +r: List<&2, Nat>, +b: A, +s: List<&2, Nat>,
  +e: {Some{Btc.Got{a, r}} == Some{Btc.Got{b, s}} : Maybe<&2, Btc.Got<A>>}) -> {r == s : List<&2, Nat>}:
  Equal.cong(Btc.Got<A>, List<&2, Nat>, g => got_r(A, g), Btc.Got{a, r}, Btc.Got{b, s}, some_inj(Btc.Got<A>, Btc.Got{d, Nil{}}, Btc.Got{a, r}, Btc.Got{b, s}, e))


def octs_app(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +ax: Laws.Octets(xs), +ay: Laws.Octets(ys)) -> Laws.Octets(Btc.cat(xs, ys)):
  match xs:
    case Nil{}:
      ay
    case Con{+x, +t}:
      (+hx, +at) = ax
      (hx, octs_app(t, ys, at, ay))


def div_bound(+x: Nat, +p: Nat, +h: MNat.lt(x, Nat.mul(p, 256n))) -> MNat.lt(Nat.div(x, 256n), p):
  no_le = Equal.trans(Bool, Nat.is_le(p, Nat.div(x, 256n)), Nat.is_le(Nat.mul(p, 256n), x), False{},
    MNat.le_div_iff_mul_le(p, x, 255n), MNat.not_le_of_lt(x, Nat.mul(p, 256n), h))
  MNat.lt_of_not_le(p, Nat.div(x, 256n), no_le)

def G(-A: Data, +a: A, +r: List<&2, Nat>) -> Maybe<&2, Btc.Got<A>>:
  Some{Btc.Got{a, r}}

def rt_le(+k: Nat, +x: Nat, +rest: List<&2, Nat>, +h: MNat.lt(x, Btc.pow256(k))) ->
  {Btc.rle(k, Btc.cat(Btc.le(k, x), rest)) == G(Nat, x, rest) : Maybe<&2, Btc.Got<Nat>>}:
  match k:
    case 0n:
      match x:
        case 0n:
          {==}
        case 1n+p:
          Empty.absurd({Btc.rle(0n, Btc.cat(Btc.le(0n, 1n+p), rest)) == G(Nat, 1n+p, rest) : Maybe<&2, Btc.Got<Nat>>},
            MNat.lt_zero(p, MNat.lt_of_succ_lt_succ(p, 0n, h)))
    case 1n+j:
      +d = Nat.div(x, 256n)
      +m = Nat.mod(x, 256n)
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(j, Btc.cat(Btc.le(j, d), rest)), G(Nat, d, rest), rt_le(j, d, rest, div_bound(x, Btc.pow256(j), h))) :
        {Btc.rle.cons(m, _) == G(Nat, x, rest) : Maybe<&2, Btc.Got<Nat>>}
      %MNat.add_comm(Nat.mul(d, 256n), m) : {G(Nat, _, rest) == G(Nat, x, rest) : Maybe<&2, Btc.Got<Nat>>}
      %MNat.div_mod_eq(x, 255n) : {G(Nat, Nat.add(Nat.mul(d, 256n), m), rest) == G(Nat, _, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}

def mod_digit(+b: Nat, +v: Nat, +hb: MNat.lt(b, 256n)) -> {Nat.mod(Nat.add(b, Nat.mul(v, 256n)), 256n) == b : Nat}:
  %MNat.add_mul_mod_self_right_sym(b, 256n, v) : {_ == b : Nat}
  MNat.mod_eq_of_lt(b, 256n, hb)

def div_digit(+b: Nat, +v: Nat, +hb: MNat.lt(b, 256n)) -> {Nat.div(Nat.add(b, Nat.mul(v, 256n)), 256n) == v : Nat}:
  %MNat.add_mul_div_right_sym(b, v, 255n) : {_ == v : Nat}
  %Equal.sym(Nat, Nat.div(b, 256n), 0n, MNat.div_eq_zero_of_le(b, 255n, MNat.le_of_lt_succ(b, 255n, hb))) : {Nat.add(_, v) == v : Nat}
  {==}

def succ_le(+v: Nat, +p: Nat, +hv: MNat.lt(v, p)) -> MNat.le(Nat.add(256n, Nat.mul(v, 256n)), Nat.mul(p, 256n)):
  %MNat.add_comm(Nat.mul(v, 256n), 256n) : MNat.le(_, Nat.mul(p, 256n))
  %MNat.succ_mul(v, 256n) : MNat.le(_, Nat.mul(p, 256n))
  MNat.mul_le_mul_right(1n+v, p, 256n, MNat.succ_le_of_lt(v, p, hv))

def digit_bound(+b: Nat, +v: Nat, +p: Nat, +hb: MNat.lt(b, 256n), +hv: MNat.lt(v, p)) -> MNat.lt(Nat.add(b, Nat.mul(v, 256n)), Nat.mul(p, 256n)):
  a = MNat.add_lt_add_right(b, 256n, Nat.mul(v, 256n), hb)
  MNat.lt_of_lt_of_le(Nat.add(b, Nat.mul(v, 256n)), Nat.add(256n, Nat.mul(v, 256n)), Nat.mul(p, 256n), a, succ_le(v, p, hv))

def CNLE(+k: Nat, +bs: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>) -> Data:
  +Sigma<{bs == Btc.cat(Btc.le(k, v), r) : List<&2, Nat>}, _ => +Sigma<MNat.lt(v, Btc.pow256(k)), _ => Laws.Octets(r)>>

def cn_le.eq(+j: Nat, +b: Nat, +t: List<&2, Nat>, +w: Nat, +s: List<&2, Nat>, +hb: MNat.lt(b, 256n),
  +et: {t == Btc.cat(Btc.le(j, w), s) : List<&2, Nat>}) -> {Con{b, t} == Btc.cat(Btc.le(1n+j, Nat.add(b, Nat.mul(w, 256n))), s) : List<&2, Nat>}:
  +x = Nat.add(b, Nat.mul(w, 256n))
  %Equal.sym(Nat, Nat.mod(x, 256n), b, mod_digit(b, w, hb)) : {Con{b, t} == Con{_, Btc.cat(Btc.le(j, Nat.div(x, 256n)), s)} : List<&2, Nat>}
  %Equal.sym(Nat, Nat.div(x, 256n), w, div_digit(b, w, hb)) : {Con{b, t} == Con{b, Btc.cat(Btc.le(j, _), s)} : List<&2, Nat>}
  %et : {Con{b, t} == Con{b, _} : List<&2, Nat>}
  {==}

def cn_le.build(+j: Nat, +b: Nat, +t: List<&2, Nat>, +w: Nat, +s: List<&2, Nat>, +hb: MNat.lt(b, 256n), +c: CNLE(j, t, w, s)) ->
  CNLE(1n+j, Con{b, t}, Nat.add(b, Nat.mul(w, 256n)), s):
  (+et, +rest) = c
  (+hw, +os) = rest
  (cn_le.eq(j, b, t, w, s, hb, et), (digit_bound(b, w, Btc.pow256(j), hb, hw), os))

def cn_le.cons(m: Maybe<&2, Btc.Got<Nat>>, +j: Nat, +b: Nat, +t: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>, +hb: MNat.lt(b, 256n),
  +em: {Btc.rle(j, t) == m : Maybe<&2, Btc.Got<Nat>>}, +e: {Btc.rle.cons(b, m) == G(Nat, v, r) : Maybe<&2, Btc.Got<Nat>>},
  ih: @w:Nat -> @s:List<&2, Nat> -> {Btc.rle(j, t) == G(Nat, w, s) : Maybe<&2, Btc.Got<Nat>>} -> CNLE(j, t, w, s)) -> CNLE(1n+j, Con{b, t}, v, r):
  match m:
    case None{}:
      Empty.absurd(CNLE(1n+j, Con{b, t}, v, r), none_some(Btc.Got<Nat>, Btc.Got{v, r}, e))
    case Some{Btc.Got{+w, +s}}:
      +x = Nat.add(b, Nat.mul(w, 256n))
      ev = got_val(Nat, 0n, x, s, v, r, e)
      er = got_rest(Nat, 0n, x, s, v, r, e)
      %ev : CNLE(1n+j, Con{b, t}, _, r)
      %er : CNLE(1n+j, Con{b, t}, x, _)
      cn_le.build(j, b, t, w, s, hb, ih(w, s, em))


def not_lt_false(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  MNat.le_of_not_lt(a, b, h)


def mul_bound.le(+d: Nat, +p: Nat, +h: MNat.lt(d, p)) -> MNat.le(Nat.add(Nat.mul(d, 256n), 256n), Nat.mul(p, 256n)):
  %MNat.succ_mul(d, 256n) : MNat.le(_, Nat.mul(p, 256n))
  MNat.mul_le_mul_right(1n+d, p, 256n, MNat.succ_le_of_lt(d, p, h))

def mul_bound(+x: Nat, +p: Nat, +h: MNat.lt(Nat.div(x, 256n), p)) -> MNat.lt(x, Nat.mul(p, 256n)):
  +d = Nat.div(x, 256n)
  +m = Nat.mod(x, 256n)
  %MNat.div_mod_eq(x, 255n) : MNat.lt(_, Nat.mul(p, 256n))
  MNat.lt_of_lt_of_le(Nat.add(Nat.mul(d, 256n), m), Nat.add(Nat.mul(d, 256n), 256n), Nat.mul(p, 256n),
    MNat.add_lt_add_left(m, 256n, Nat.mul(d, 256n), MNat.mod_lt(x, 255n)),
    mul_bound.le(d, p, h))

def lt_one(+x: Nat, +h: MNat.lt(x, 1n)) -> {Nat.is_eq(x, 0n) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+q:
      Empty.absurd({Nat.is_eq(1n+q, 0n) == True{} : Bool}, MNat.lt_zero(q, MNat.lt_of_succ_lt_succ(q, 0n, h)))


def zero_lt_one(+x: Nat, +e: {x == 0n : Nat}) -> MNat.lt(x, Btc.pow256(0n)):
  %Equal.sym(Nat, x, 0n, e) : MNat.lt(_, Btc.pow256(0n))
  {==}

def fits_lt(+k: Nat, +x: Nat, +h: {Btc.fits(k, x) == True{} : Bool}) -> MNat.lt(x, Btc.pow256(k)):
  match k:
    case 0n:
      zero_lt_one(x, MNat.eq_of_is_eq(x, 0n, h))
    case 1n+j:
      mul_bound(x, Btc.pow256(j), fits_lt(j, Nat.div(x, 256n), h))

def lt_fits(+k: Nat, +x: Nat, +h: MNat.lt(x, Btc.pow256(k))) -> {Btc.fits(k, x) == True{} : Bool}:
  match k:
    case 0n:
      lt_one(x, h)
    case 1n+j:
      lt_fits(j, Nat.div(x, 256n), div_bound(x, Btc.pow256(j), h))

def vrt.big(b: Bool, +n: Nat, +rest: List<&2, Nat>, +hn: Laws.W32(n),
  +ea: {Nat.is_lt(n, 253n) == False{} : Bool}, +eb: {Btc.fits(2n, n) == b : Bool}) ->
  {Btc.rvarint(Btc.cat(Btc.varint(n), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(n, 253n), False{}, ea) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, [n], Bool.pick(List<&2, Nat>, Btc.fits(2n, n), Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)})), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Btc.fits(2n, n), True{}, eb) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)}), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(2n, Btc.cat(Btc.le(2n, n), rest)), G(Nat, n, rest), rt_le(2n, n, rest, fits_lt(2n, n, eb))) :
        {Btc.at_least(253n, _) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Nat.is_le(253n, n), True{}, not_lt_false(n, 253n, ea)) :
        {Bool.pick(Maybe<&2, Btc.Got<Nat>>, _, G(Nat, n, rest), None{}) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(n, 253n), False{}, ea) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, [n], Bool.pick(List<&2, Nat>, Btc.fits(2n, n), Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)})), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Btc.fits(2n, n), False{}, eb) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)}), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, n), rest)), G(Nat, n, rest), rt_le(4n, n, rest, fits_lt(4n, n, hn))) :
        {Btc.wide(_) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Btc.fits(2n, n), False{}, eb) :
        {Bool.pick(Maybe<&2, Btc.Got<Nat>>, _, None{}, G(Nat, n, rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}

def vrt(a: Bool, +n: Nat, +rest: List<&2, Nat>, +hn: Laws.W32(n),
  +ea: {Nat.is_lt(n, 253n) == a : Bool}) ->
  {Btc.rvarint(Btc.cat(Btc.varint(n), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}:
  match a:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(n, 253n), True{}, ea) :
        {Btc.rvarint(Btc.cat(Bool.pick(List<&2, Nat>, _, [n], Bool.pick(List<&2, Nat>, Btc.fits(2n, n), Con{253n, Btc.le(2n, n)}, Con{254n, Btc.le(4n, n)})), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      %Equal.sym(Bool, Nat.is_lt(n, 253n), True{}, ea) : {Btc.rvarint.small(_, n, rest) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}
      {==}
    case False{}:
      vrt.big(Btc.fits(2n, n), n, rest, hn, ea, {==})

# Every 32-bit size reads back from its CompactSize.
def rt_varint(+n: Nat, +rest: List<&2, Nat>, +hn: Laws.W32(n)) ->
  {Btc.rvarint(Btc.cat(Btc.varint(n), rest)) == G(Nat, n, rest) : Maybe<&2, Btc.Got<Nat>>}:
  vrt(Nat.is_lt(n, 253n), n, rest, hn, {==})

def ssoc(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +zs: List<&2, Nat>) -> {Btc.cat(xs, Btc.cat(ys, zs)) == Btc.cat(Btc.cat(xs, ys), zs) : List<&2, Nat>}:
  Equal.sym(List<&2, Nat>, Btc.cat(Btc.cat(xs, ys), zs), Btc.cat(xs, Btc.cat(ys, zs)), MList.append_assoc(&2, Nat, xs, ys, zs))

# One parse step that succeeds: then continues with the parsed value and rest.
def bind(-A: Data, -B: Data, -m: Maybe<&2, Btc.Got<A>>, -a: A, -r: List<&2, Nat>, -k: A -> List<&2, Nat> -> Maybe<&2, Btc.Got<B>>, -z: Maybe<&2, Btc.Got<B>>,
  +e1: {m == Some{Btc.Got{a, r}} : Maybe<&2, Btc.Got<A>>}, +e2: {k(a, r) == z : Maybe<&2, Btc.Got<B>>}) -> {Btc.then(A, B, m, k) == z : Maybe<&2, Btc.Got<B>>}:
  %Equal.sym(Maybe<&2, Btc.Got<A>>, m, Some{Btc.Got{a, r}}, e1) : {Btc.then(A, B, _, k) == z : Maybe<&2, Btc.Got<B>>}
  e2

def rt_bytes(+xs: List<&2, Nat>, +rest: List<&2, Nat>) -> {Btc.rbytes(Btc.len(xs), Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(Btc.len(t), Btc.cat(t, rest)), G(List<&2, Nat>, t, rest), rt_bytes(t, rest)) : {Btc.rbytes.cons(b, _) == G(List<&2, Nat>, Con{b, t}, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}
      {==}

def rt_bytes32(+xs: List<&2, Nat>, +rest: List<&2, Nat>, +h: {Btc.len(xs) == 32n : Nat}) -> {Btc.rbytes(32n, Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  %h : {Btc.rbytes(_, Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}
  rt_bytes(xs, rest)

def rt_varbytes(+xs: List<&2, Nat>, +rest: List<&2, Nat>, +h: Laws.W32(Btc.len(xs))) -> {Btc.rvarbytes(Btc.cat(Btc.varbytes(xs), rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  +n = Btc.len(xs)
  %ssoc(Btc.varint(n), xs, rest) : {Btc.rvarbytes(_) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}
  bind(Nat, List<&2, Nat>, Btc.rvarint(Btc.cat(Btc.varint(n), Btc.cat(xs, rest))), n, Btc.cat(xs, rest), u => r => Btc.rbytes(u, r), G(List<&2, Nat>, xs, rest),
    rt_varint(n, Btc.cat(xs, rest), h), rt_bytes(xs, rest))

def rt_stack(+ws: List<&2, List<&2, Nat>>, +rest: List<&2, Nat>, +it: Laws.Items(ws)) -> {Btc.rstack(Btc.count(List<&2, Nat>, ws), Btc.cat(Btc.stack(ws), rest)) == G(List<&2, List<&2, Nat>>, ws, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+w, +t}:
      (+sz, +it2) = it
      (+oc, +hw) = sz
      %ssoc(Btc.varbytes(w), Btc.stack(t), rest) : {Btc.rstack(1n+Btc.count(List<&2, Nat>, t), _) == G(List<&2, List<&2, Nat>>, Con{w, t}, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}
      bind(List<&2, Nat>, List<&2, List<&2, Nat>>, Btc.rvarbytes(Btc.cat(Btc.varbytes(w), Btc.cat(Btc.stack(t), rest))), w, Btc.cat(Btc.stack(t), rest),
        x => r => Btc.then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(Btc.count(List<&2, Nat>, t), r), xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2)), G(List<&2, List<&2, Nat>>, Con{w, t}, rest),
        rt_varbytes(w, Btc.cat(Btc.stack(t), rest), hw),
        bind(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(Btc.count(List<&2, Nat>, t), Btc.cat(Btc.stack(t), rest)), t, rest, xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{w, xs}, r2), G(List<&2, List<&2, Nat>>, Con{w, t}, rest),
          rt_stack(t, rest, it2), {==}))

def rt_witness(+ws: List<&2, List<&2, Nat>>, +rest: List<&2, Nat>, +st: Laws.Stack(ws)) -> {Btc.rwitness(Btc.cat(Btc.witness(ws), rest)) == G(List<&2, List<&2, Nat>>, ws, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}:
  (+it, +hc) = st
  +n = Btc.count(List<&2, Nat>, ws)
  %ssoc(Btc.varint(n), Btc.stack(ws), rest) : {Btc.rwitness(_) == G(List<&2, List<&2, Nat>>, ws, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}
  bind(Nat, List<&2, List<&2, Nat>>, Btc.rvarint(Btc.cat(Btc.varint(n), Btc.cat(Btc.stack(ws), rest))), n, Btc.cat(Btc.stack(ws), rest), u => r => Btc.rstack(u, r), G(List<&2, List<&2, Nat>>, ws, rest),
    rt_varint(n, Btc.cat(Btc.stack(ws), rest), hc), rt_stack(ws, rest, it))

def strip.one(i: Btc.TxIn) -> Btc.TxIn:
  match i:
    case Btc.TxIn{+p, +s, +q, +w}:
      Btc.TxIn{p, s, q, Nil{}}

# The inputs without their witnesses, as the body of a transaction carries them.
def strip(xs: List<&2, Btc.TxIn>) -> List<&2, Btc.TxIn>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      Con{strip.one(x), strip(t)}

def rt_txin(+i: Btc.TxIn, +rest: List<&2, Nat>, +h: Laws.In(i)) -> {Btc.rtxin(Btc.cat(Btc.txin(i), rest)) == G(Btc.TxIn, strip.one(i), rest) : Maybe<&2, Btc.Got<Btc.TxIn>>}:
  match i:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +script, +seq, +w}:
      (+hlen, +h1) = h
      (+oc, +h2) = h1
      (+hv, +h3) = h2
      (+sz, +h4) = h3
      (+so, +hs) = sz
      (+hq, +st) = h4
      +R3 = Btc.cat(Btc.le(4n, seq), rest)
      +R2 = Btc.cat(Btc.varbytes(script), R3)
      +R1 = Btc.cat(Btc.le(4n, vout), R2)
      +GI = G(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, script, seq, Nil{}}, rest)
      %ssoc(txid, Btc.cat(Btc.le(4n, vout), Btc.cat(Btc.varbytes(script), Btc.le(4n, seq))), rest) : {Btc.rtxin(_) == GI : Maybe<&2, Btc.Got<Btc.TxIn>>}
      %ssoc(Btc.le(4n, vout), Btc.cat(Btc.varbytes(script), Btc.le(4n, seq)), rest) : {Btc.rtxin(Btc.cat(txid, _)) == GI : Maybe<&2, Btc.Got<Btc.TxIn>>}
      %ssoc(Btc.varbytes(script), Btc.le(4n, seq), rest) : {Btc.rtxin(Btc.cat(txid, Btc.cat(Btc.le(4n, vout), _))) == GI : Maybe<&2, Btc.Got<Btc.TxIn>>}
      bind(List<&2, Nat>, Btc.TxIn, Btc.rbytes(32n, Btc.cat(txid, R1)), txid, R1,
        a => r1 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r1), b => r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), c => r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4)))), GI,
        rt_bytes32(txid, R1, hlen),
        bind(Nat, Btc.TxIn, Btc.rle(4n, R1), vout, R2,
          b => r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), c => r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, b}, c, d, Nil{}}, r4))), GI,
          rt_le(4n, vout, R2, fits_lt(4n, vout, hv)),
          bind(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(R2), script, R3,
            c => r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, c, d, Nil{}}, r4)), GI,
            rt_varbytes(script, R3, hs),
            bind(Nat, Btc.TxIn, Btc.rle(4n, R3), seq, rest,
              d => r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, script, d, Nil{}}, r4), GI,
              rt_le(4n, seq, rest, fits_lt(4n, seq, hq)), {==}))))

def rt_txout(+o: Btc.TxOut, +rest: List<&2, Nat>, +h: Laws.Out(o)) -> {Btc.rtxout(Btc.cat(Btc.txout(o), rest)) == G(Btc.TxOut, o, rest) : Maybe<&2, Btc.Got<Btc.TxOut>>}:
  match o:
    case Btc.TxOut{Btc.Sats{+hi, +lo}, +script}:
      (+hh, +h1) = h
      (+hl, +sz) = h1
      (+so, +hs) = sz
      +R2 = Btc.cat(Btc.varbytes(script), rest)
      +R1 = Btc.cat(Btc.le(4n, hi), R2)
      +GO = G(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, lo}, script}, rest)
      %ssoc(Btc.le(4n, lo), Btc.cat(Btc.le(4n, hi), Btc.varbytes(script)), rest) : {Btc.rtxout(_) == GO : Maybe<&2, Btc.Got<Btc.TxOut>>}
      %ssoc(Btc.le(4n, hi), Btc.varbytes(script), rest) : {Btc.rtxout(Btc.cat(Btc.le(4n, lo), _)) == GO : Maybe<&2, Btc.Got<Btc.TxOut>>}
      bind(Nat, Btc.TxOut, Btc.rle(4n, Btc.cat(Btc.le(4n, lo), R1)), lo, R1,
        a => r1 => Btc.then(Nat, Btc.TxOut, Btc.rle(4n, r1), b => r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), c => r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, r3))), GO,
        rt_le(4n, lo, R1, fits_lt(4n, lo, hl)),
        bind(Nat, Btc.TxOut, Btc.rle(4n, R1), hi, R2,
          b => r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), c => r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, lo}, c}, r3)), GO,
          rt_le(4n, hi, R2, fits_lt(4n, hi, hh)),
          bind(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(R2), script, rest,
            c => r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, lo}, c}, r3), GO,
            rt_varbytes(script, rest, hs), {==})))

def rt_ins(+xs: List<&2, Btc.TxIn>, +rest: List<&2, Nat>, +h: Laws.Ins(xs)) -> {Btc.rins(Btc.count(Btc.TxIn, xs), Btc.cat(Btc.ins(xs), rest)) == G(List<&2, Btc.TxIn>, strip(xs), rest) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      (+hx, +ht) = h
      +GS = G(List<&2, Btc.TxIn>, Con{strip.one(x), strip(t)}, rest)
      %ssoc(Btc.txin(x), Btc.ins(t), rest) : {Btc.rins(1n+Btc.count(Btc.TxIn, t), _) == GS : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}
      bind(Btc.TxIn, List<&2, Btc.TxIn>, Btc.rtxin(Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(t), rest))), strip.one(x), Btc.cat(Btc.ins(t), rest),
        y => r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(Btc.count(Btc.TxIn, t), r), ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{y, ys}, r2)), GS,
        rt_txin(x, Btc.cat(Btc.ins(t), rest), hx),
        bind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(Btc.count(Btc.TxIn, t), Btc.cat(Btc.ins(t), rest)), strip(t), rest, ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{strip.one(x), ys}, r2), GS,
          rt_ins(t, rest, ht), {==}))

def rt_outs(+ys: List<&2, Btc.TxOut>, +rest: List<&2, Nat>, +h: Laws.Outs(ys)) -> {Btc.routs(Btc.count(Btc.TxOut, ys), Btc.cat(Btc.outs(ys), rest)) == G(List<&2, Btc.TxOut>, ys, rest) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      (+hy, +ht) = h
      +GS = G(List<&2, Btc.TxOut>, Con{y, t}, rest)
      %ssoc(Btc.txout(y), Btc.outs(t), rest) : {Btc.routs(1n+Btc.count(Btc.TxOut, t), _) == GS : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}
      bind(Btc.TxOut, List<&2, Btc.TxOut>, Btc.rtxout(Btc.cat(Btc.txout(y), Btc.cat(Btc.outs(t), rest))), y, Btc.cat(Btc.outs(t), rest),
        z => r => Btc.then(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(Btc.count(Btc.TxOut, t), r), zs => r2 => Btc.give(List<&2, Btc.TxOut>, Con{z, zs}, r2)), GS,
        rt_txout(y, Btc.cat(Btc.outs(t), rest), hy),
        bind(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(Btc.count(Btc.TxOut, t), Btc.cat(Btc.outs(t), rest)), t, rest, zs => r2 => Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2), GS,
          rt_outs(t, rest, ht), {==}))

def rt_wits(+xs: List<&2, Btc.TxIn>, +rest: List<&2, Nat>, +h: Laws.Ins(xs)) -> {Btc.rwits(strip(xs), Btc.cat(Btc.witnesses(xs), rest)) == G(List<&2, Btc.TxIn>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}, +t}:
      (+hx, +ht) = h
      (+hlen, +h1) = hx
      (+oc, +h2) = h1
      (+hv, +h3) = h2
      (+sz, +h4) = h3
      (+hq, +st) = h4
      +p : Btc.OutPoint = Btc.OutPoint{txid, vout}
      +GW = G(List<&2, Btc.TxIn>, Con{Btc.TxIn{p, s, q, w}, t}, rest)
      %ssoc(Btc.witness(w), Btc.witnesses(t), rest) : {Btc.rwits(Con{Btc.TxIn{p, s, q, Nil{}}, strip(t)}, _) == GW : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}
      bind(List<&2, List<&2, Nat>>, List<&2, Btc.TxIn>, Btc.rwitness(Btc.cat(Btc.witness(w), Btc.cat(Btc.witnesses(t), rest))), w, Btc.cat(Btc.witnesses(t), rest),
        u => r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(strip(t), r), ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{p, s, q, u}, ys}, r2)), GW,
        rt_witness(w, Btc.cat(Btc.witnesses(t), rest), st),
        bind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(strip(t), Btc.cat(Btc.witnesses(t), rest)), t, rest, ys => r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{p, s, q, w}, ys}, r2), GW,
          rt_wits(t, rest, ht), {==}))

# Without witnesses, stripping them changes nothing.
def strip_id(+xs: List<&2, Btc.TxIn>, +e: {Btc.segwit(xs) == False{} : Bool}) -> {strip(xs) == xs : List<&2, Btc.TxIn>}:
  match xs:
    case Nil{}:
      {==}
    case Con{Btc.TxIn{+p, +s, +q, Nil{}}, +t}:
      %Equal.sym(List<&2, Btc.TxIn>, strip(t), t, strip_id(t, e)) : {Con{Btc.TxIn{p, s, q, Nil{}}, _} == Con{Btc.TxIn{p, s, q, Nil{}}, t} : List<&2, Btc.TxIn>}
      {==}
    case Con{Btc.TxIn{+p, +s, +q, Con{+w, +ws}}, +t}:
      Empty.absurd({strip(Con{Btc.TxIn{p, s, q, Con{w, ws}}, t}) == Con{Btc.TxIn{p, s, q, Con{w, ws}}, t} : List<&2, Btc.TxIn>}, no2(e))

def rt_le_end(+x: Nat, +h: Laws.W32(x)) -> {Btc.rle(4n, Btc.le(4n, x)) == G(Nat, x, Nil{}) : Maybe<&2, Btc.Got<Nat>>}:
  %MList.append_nil(&2, Nat, Btc.le(4n, x)) : {Btc.rle(4n, _) == G(Nat, x, Nil{}) : Maybe<&2, Btc.Got<Nat>>}
  rt_le(4n, x, Nil{}, fits_lt(4n, x, h))

# The first octet is not 0, so it is not a SegWit marker.
def NZ(bs: List<&2, Nat>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, +t}:
      {Nat.is_eq(b, 0n) == False{} : Bool}

def form_legacy(+v: Nat, +bs: List<&2, Nat>, +nz: NZ(bs)) -> {Btc.rtx.form(v, bs) == Btc.rlegacy(v, Btc.rbody(bs)) : Maybe<&2, Btc.Tx>}:
  match bs:
    case Nil{}:
      {==}
    case Con{0n, +t}:
      Empty.absurd({Btc.rtx.form(v, Con{0n, t}) == Btc.rlegacy(v, Btc.rbody(Con{0n, t})) : Maybe<&2, Btc.Tx>}, no2(nz))
    case Con{1n+c, +t}:
      {==}

def nz.big(b: Bool, +m: Nat, +rest: List<&2, Nat>, +ea: {Nat.is_lt(1n+m, 253n) == False{} : Bool}, +eb: {Btc.fits(2n, 1n+m) == b : Bool}) ->
  NZ(Btc.cat(Btc.varint(1n+m), rest)):
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(1n+m, 253n), False{}, ea) :
        NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, [1n+m], Bool.pick(List<&2, Nat>, Btc.fits(2n, 1n+m), Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)})), rest))
      %Equal.sym(Bool, Btc.fits(2n, 1n+m), True{}, eb) : NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)}), rest))
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_lt(1n+m, 253n), False{}, ea) :
        NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, [1n+m], Bool.pick(List<&2, Nat>, Btc.fits(2n, 1n+m), Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)})), rest))
      %Equal.sym(Bool, Btc.fits(2n, 1n+m), False{}, eb) : NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)}), rest))
      {==}

def nz_varint(a: Bool, +m: Nat, +rest: List<&2, Nat>, +ea: {Nat.is_lt(1n+m, 253n) == a : Bool}) -> NZ(Btc.cat(Btc.varint(1n+m), rest)):
  match a:
    case True{}:
      %Equal.sym(Bool, Nat.is_lt(1n+m, 253n), True{}, ea) :
        NZ(Btc.cat(Bool.pick(List<&2, Nat>, _, [1n+m], Bool.pick(List<&2, Nat>, Btc.fits(2n, 1n+m), Con{253n, Btc.le(2n, 1n+m)}, Con{254n, Btc.le(4n, 1n+m)})), rest))
      {==}
    case False{}:
      nz.big(Btc.fits(2n, 1n+m), m, rest, ea, {==})

def rt_body(+xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +rest: List<&2, Nat>, +hi: Laws.Ins(xs), +hc: Laws.W32(Btc.count(Btc.TxIn, xs)), +ho: Laws.Outs(ys), +hd: Laws.W32(Btc.count(Btc.TxOut, ys))) ->
  {Btc.rbody(Btc.cat(Btc.body(xs, ys), rest)) == G(Btc.Body, Btc.Body{strip(xs), ys}, rest) : Maybe<&2, Btc.Got<Btc.Body>>}:
  +cx = Btc.count(Btc.TxIn, xs)
  +cy = Btc.count(Btc.TxOut, ys)
  +R3 = Btc.cat(Btc.outs(ys), rest)
  +R2 = Btc.cat(Btc.varint(cy), R3)
  +R1 = Btc.cat(Btc.ins(xs), R2)
  +GB = G(Btc.Body, Btc.Body{strip(xs), ys}, rest)
  %ssoc(Btc.varint(cx), Btc.cat(Btc.ins(xs), Btc.cat(Btc.varint(cy), Btc.outs(ys))), rest) : {Btc.rbody(_) == GB : Maybe<&2, Btc.Got<Btc.Body>>}
  %ssoc(Btc.ins(xs), Btc.cat(Btc.varint(cy), Btc.outs(ys)), rest) : {Btc.rbody(Btc.cat(Btc.varint(cx), _)) == GB : Maybe<&2, Btc.Got<Btc.Body>>}
  %ssoc(Btc.varint(cy), Btc.outs(ys), rest) : {Btc.rbody(Btc.cat(Btc.varint(cx), Btc.cat(Btc.ins(xs), _))) == GB : Maybe<&2, Btc.Got<Btc.Body>>}
  bind(Nat, Btc.Body, Btc.rvarint(Btc.cat(Btc.varint(cx), R1)), cx, R1,
    n => r1 => Btc.then(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(n, r1), a => r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), m => r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), b => r4 => Btc.give(Btc.Body, Btc.Body{a, b}, r4)))), GB,
    rt_varint(cx, R1, hc),
    bind(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(cx, R1), strip(xs), R2,
      a => r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), m => r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), b => r4 => Btc.give(Btc.Body, Btc.Body{a, b}, r4))), GB,
      rt_ins(xs, R2, hi),
      bind(Nat, Btc.Body, Btc.rvarint(R2), cy, R3,
        m => r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), b => r4 => Btc.give(Btc.Body, Btc.Body{strip(xs), b}, r4)), GB,
        rt_varint(cy, R3, hd),
        bind(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(cy, R3), ys, rest, b => r4 => Btc.give(Btc.Body, Btc.Body{strip(xs), b}, r4), GB,
          rt_outs(ys, rest, ho), {==}))))

def rt_form(sw: Bool, +v: Nat, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +lt: Nat, +hv: Laws.W32(v), +hl: Laws.W32(lt), +hi: Laws.Ins(Con{x, xs}),
  +hc: Laws.W32(Btc.count(Btc.TxIn, Con{x, xs})), +ho: Laws.Outs(ys), +hd: Laws.W32(Btc.count(Btc.TxOut, ys)), +e: {Btc.segwit(Con{x, xs}) == sw : Bool}) ->
  {Btc.parse(Btc.serialize.form(sw, Btc.Tx{v, Con{x, xs}, ys, lt})) == Some{Btc.Tx{v, Con{x, xs}, ys, lt}} : Maybe<&2, Btc.Tx>}:
  match sw:
    case True{}:
      +X : List<&2, Btc.TxIn> = Con{x, xs}
      +TX : Btc.Tx = Btc.Tx{v, X, ys, lt}
      +E = Btc.le(4n, lt)
      +W = Btc.cat(Btc.witnesses(X), E)
      +REST = Btc.cat([0n, 1n], Btc.cat(Btc.body(X, ys), W))
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, v), REST)), G(Nat, v, REST), rt_le(4n, v, REST, fits_lt(4n, v, hv))) : {Btc.rtx(_) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Btc.Body>>, Btc.rbody(Btc.cat(Btc.body(X, ys), W)), G(Btc.Body, Btc.Body{strip(X), ys}, W), rt_body(X, ys, W, hi, hc, ho, hd)) : {Btc.rsegwit(v, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>, Btc.rwits(strip(X), W), G(List<&2, Btc.TxIn>, X, E), rt_wits(X, E, hi)) : {Btc.rsegwit.wits(v, ys, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Bool, Btc.segwit(X), True{}, e) : {Bool.pick(Maybe<&2, Btc.Tx>, _, Btc.final(v, X, ys, Btc.rle(4n, E)), None{}) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, E), G(Nat, lt, Nil{}), rt_le_end(lt, hl)) : {Btc.final(v, X, ys, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      {==}
    case False{}:
      +X : List<&2, Btc.TxIn> = Con{x, xs}
      +TX : Btc.Tx = Btc.Tx{v, X, ys, lt}
      +E = Btc.le(4n, lt)
      +cx = Btc.count(Btc.TxIn, X)
      +cy = Btc.count(Btc.TxOut, ys)
      +Z = Btc.cat(Btc.ins(X), Btc.cat(Btc.varint(cy), Btc.outs(ys)))
      +REST = Btc.cat(Btc.varint(cx), Btc.cat(Z, E))
      +nz = nz_varint(Nat.is_lt(1n+Btc.count(Btc.TxIn, xs), 253n), Btc.count(Btc.TxIn, xs), Btc.cat(Z, E), {==})
      %ssoc(Btc.varint(cx), Z, E) : {Btc.parse(Btc.cat(Btc.le(4n, v), _)) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, v), REST)), G(Nat, v, REST), rt_le(4n, v, REST, fits_lt(4n, v, hv))) : {Btc.rtx(_) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Tx>, Btc.rtx.form(v, REST), Btc.rlegacy(v, Btc.rbody(REST)), form_legacy(v, REST, nz)) : {_ == Some{TX} : Maybe<&2, Btc.Tx>}
      %MList.append_assoc(&2, Nat, Btc.varint(cx), Z, E) : {Btc.rlegacy(v, Btc.rbody(_)) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Btc.Body>>, Btc.rbody(Btc.cat(Btc.body(X, ys), E)), G(Btc.Body, Btc.Body{strip(X), ys}, E), rt_body(X, ys, E, hi, hc, ho, hd)) : {Btc.rlegacy(v, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(List<&2, Btc.TxIn>, strip(X), X, strip_id(X, e)) : {Btc.rlegacy(v, Some{Btc.Got{Btc.Body{_, ys}, E}}) == Some{TX} : Maybe<&2, Btc.Tx>}
      %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, E), G(Nat, lt, Nil{}), rt_le_end(lt, hl)) : {Btc.final(v, X, ys, _) == Some{TX} : Maybe<&2, Btc.Tx>}
      {==}


def cn_le(+k: Nat, +bs: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rle(k, bs) == G(Nat, v, r) : Maybe<&2, Btc.Got<Nat>>}) -> CNLE(k, bs, v, r):
  match k bs:
    case 0n _:
      %got_val(Nat, 0n, 0n, bs, v, r, e) : CNLE(0n, bs, _, r)
      %got_rest(Nat, 0n, 0n, bs, v, r, e) : CNLE(0n, bs, 0n, _)
      ({==}, ({==}, o))
    case 1n+j Nil{}:
      Empty.absurd(CNLE(1n+j, Nil{}, v, r), none_some(Btc.Got<Nat>, Btc.Got{v, r}, e))
    case 1n+j Con{+b, +t}:
      (+hb, +ot) = o
      cn_le.cons(Btc.rle(j, t), j, b, t, v, r, hb, {==}, e, w => s => es => cn_le(j, t, w, s, ot, es))

# A successful step: the first parse gave some a and r, and the rest of the parse succeeded from there.
def unbind(-A: Data, -B: Data, -C: Data, m: Maybe<&2, Btc.Got<A>>, -k: A -> List<&2, Nat> -> Maybe<&2, Btc.Got<B>>, +z: Btc.Got<B>,
  +e: {Btc.then(A, B, m, k) == Some{z} : Maybe<&2, Btc.Got<B>>},
  f: @a:A -> @r:List<&2, Nat> -> {m == Some{Btc.Got{a, r}} : Maybe<&2, Btc.Got<A>>} -> {k(a, r) == Some{z} : Maybe<&2, Btc.Got<B>>} -> C) -> C:
  match m:
    case None{}:
      Empty.absurd(C, none_some(Btc.Got<B>, z, e))
    case Some{Btc.Got{+a, +r}}:
      f(a, r, {==}, e)


# bs is the CompactSize of n, then r.
def CV(+bs: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.varint(n), r) : List<&2, Nat>}, Laws.Octets(r))

def big_not_small(c: Bool, +v: Nat, +ec: {Nat.is_lt(v, 253n) == c : Bool}, +ef: {Btc.fits(2n, v) == False{} : Bool}) -> {Nat.is_lt(v, 253n) == False{} : Bool}:
  match c:
    case True{}:
      +ft = lt_fits(2n, v, MNat.lt_of_lt_of_le(v, 253n, Btc.pow256(2n), ec, {==}))
      Empty.absurd({Nat.is_lt(v, 253n) == False{} : Bool}, no2(Equal.trans(Bool, True{}, Btc.fits(2n, v), False{}, Equal.sym(Bool, Btc.fits(2n, v), True{}, ft), ef)))
    case False{}:
      ec

def cn_v2.fin(+t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +c: CNLE(2n, t, v, s), +ec: {Nat.is_le(253n, v) == True{} : Bool}) -> CV(Con{253n, t}, v, s):
  (+et, +rest) = c
  (+hv, +os) = rest
  %Equal.sym(List<&2, Nat>, t, Btc.cat(Btc.le(2n, v), s), et) : Laws.Both({Con{253n, _} == Btc.cat(Btc.varint(v), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Nat.is_lt(v, 253n), False{}, MNat.not_lt_of_le(253n, v, ec)) : Laws.Both({Con{253n, Btc.cat(Btc.le(2n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, [v], Bool.pick(List<&2, Nat>, Btc.fits(2n, v), Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)})), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Btc.fits(2n, v), True{}, lt_fits(2n, v, hv)) : Laws.Both({Con{253n, Btc.cat(Btc.le(2n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)}), s) : List<&2, Nat>}, Laws.Octets(s))
  ({==}, os)

def cn_v2.k(c: Bool, +t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(2n, t) == G(Nat, v, s) : Maybe<&2, Btc.Got<Nat>>},
  +ec: {Nat.is_le(253n, v) == c : Bool}, +e: {Bool.pick(Maybe<&2, Btc.Got<Nat>>, c, G(Nat, v, s), None{}) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{253n, t}, n, r):
  match c:
    case True{}:
      %got_val(Nat, 0n, v, s, n, r, e) : CV(Con{253n, t}, _, r)
      %got_rest(Nat, 0n, v, s, n, r, e) : CV(Con{253n, t}, v, _)
      cn_v2.fin(t, v, s, cn_le(2n, t, v, s, ot, em), ec)
    case False{}:
      Empty.absurd(CV(Con{253n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))

def cn_v2(m: Maybe<&2, Btc.Got<Nat>>, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(2n, t) == m : Maybe<&2, Btc.Got<Nat>>}, +e: {Btc.at_least(253n, m) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{253n, t}, n, r):
  match m:
    case None{}:
      Empty.absurd(CV(Con{253n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case Some{Btc.Got{+v, +s}}:
      cn_v2.k(Nat.is_le(253n, v), t, v, s, n, r, ot, em, {==}, e)

def cn_v4.fin(+t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +c: CNLE(4n, t, v, s), +ec: {Btc.fits(2n, v) == False{} : Bool}) -> CV(Con{254n, t}, v, s):
  (+et, +rest) = c
  (+hv, +os) = rest
  %Equal.sym(List<&2, Nat>, t, Btc.cat(Btc.le(4n, v), s), et) : Laws.Both({Con{254n, _} == Btc.cat(Btc.varint(v), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Nat.is_lt(v, 253n), False{}, big_not_small(Nat.is_lt(v, 253n), v, {==}, ec)) : Laws.Both({Con{254n, Btc.cat(Btc.le(4n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, [v], Bool.pick(List<&2, Nat>, Btc.fits(2n, v), Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)})), s) : List<&2, Nat>}, Laws.Octets(s))
  %Equal.sym(Bool, Btc.fits(2n, v), False{}, ec) : Laws.Both({Con{254n, Btc.cat(Btc.le(4n, v), s)} == Btc.cat(Bool.pick(List<&2, Nat>, _, Con{253n, Btc.le(2n, v)}, Con{254n, Btc.le(4n, v)}), s) : List<&2, Nat>}, Laws.Octets(s))
  ({==}, os)

def cn_v4.k(c: Bool, +t: List<&2, Nat>, +v: Nat, +s: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(4n, t) == G(Nat, v, s) : Maybe<&2, Btc.Got<Nat>>},
  +ec: {Btc.fits(2n, v) == c : Bool}, +e: {Bool.pick(Maybe<&2, Btc.Got<Nat>>, c, None{}, G(Nat, v, s)) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{254n, t}, n, r):
  match c:
    case True{}:
      Empty.absurd(CV(Con{254n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case False{}:
      %got_val(Nat, 0n, v, s, n, r, e) : CV(Con{254n, t}, _, r)
      %got_rest(Nat, 0n, v, s, n, r, e) : CV(Con{254n, t}, v, _)
      cn_v4.fin(t, v, s, cn_le(4n, t, v, s, ot, em), ec)

def cn_v4(m: Maybe<&2, Btc.Got<Nat>>, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +em: {Btc.rle(4n, t) == m : Maybe<&2, Btc.Got<Nat>>}, +e: {Btc.wide(m) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{254n, t}, n, r):
  match m:
    case None{}:
      Empty.absurd(CV(Con{254n, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case Some{Btc.Got{+v, +s}}:
      cn_v4.k(Btc.fits(2n, v), t, v, s, n, r, ot, em, {==}, e)

def cn_vtag(d: Nat, +b: Nat, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +eb: {Nat.add(253n, d) == b : Nat}, +e: {Btc.rvarint.tag(d, t) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{b, t}, n, r):
  match d:
    case 0n:
      %eb : CV(Con{_, t}, n, r)
      cn_v2(Btc.rle(2n, t), t, n, r, ot, {==}, e)
    case 1n:
      %eb : CV(Con{_, t}, n, r)
      cn_v4(Btc.rle(4n, t), t, n, r, ot, {==}, e)
    case 2n+q:
      Empty.absurd(CV(Con{b, t}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))

def cn_vsmall(a: Bool, +b: Nat, +t: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +ot: Laws.Octets(t), +ea: {Nat.is_lt(b, 253n) == a : Bool},
  +e: {Btc.rvarint.small(a, b, t) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(Con{b, t}, n, r):
  match a:
    case True{}:
      %got_val(Nat, 0n, b, t, n, r, e) : CV(Con{b, t}, _, r)
      %got_rest(Nat, 0n, b, t, n, r, e) : CV(Con{b, t}, b, _)
      %Equal.sym(Bool, Nat.is_lt(b, 253n), True{}, ea) :
        Laws.Both({Con{b, t} == Btc.cat(Bool.pick(List<&2, Nat>, _, [b], Bool.pick(List<&2, Nat>, Btc.fits(2n, b), Con{253n, Btc.le(2n, b)}, Con{254n, Btc.le(4n, b)})), t) : List<&2, Nat>}, Laws.Octets(t))
      ({==}, ot)
    case False{}:
      cn_vtag(Nat.sub(b, 253n), b, t, n, r, ot, MNat.add_sub_of_le(253n, b, not_lt_false(b, 253n, ea)), e)

# A CompactSize that parses is the shortest form of its value.
def cn_varint(+bs: List<&2, Nat>, +n: Nat, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rvarint(bs) == G(Nat, n, r) : Maybe<&2, Btc.Got<Nat>>}) -> CV(bs, n, r):
  match bs:
    case Nil{}:
      Empty.absurd(CV(Nil{}, n, r), none_some(Btc.Got<Nat>, Btc.Got{n, r}, e))
    case Con{+b, +t}:
      (+hb, +ot) = o
      cn_vsmall(Nat.is_lt(b, 253n), b, t, n, r, ot, {==}, e)


# bs is xs, then r, and xs has n octets.
def CB(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(xs, r) : List<&2, Nat>}, Laws.Both({Btc.len(xs) == n : Nat}, Laws.Octets(r)))

def cn_bytes.build(+j: Nat, +b: Nat, +t: List<&2, Nat>, +ys: List<&2, Nat>, +s: List<&2, Nat>, +c: CB(j, t, ys, s)) -> CB(1n+j, Con{b, t}, Con{b, ys}, s):
  (+et, +rest) = c
  (+el, +os) = rest
  %Equal.sym(List<&2, Nat>, t, Btc.cat(ys, s), et) : Laws.Both({Con{b, _} == Con{b, Btc.cat(ys, s)} : List<&2, Nat>}, Laws.Both({Btc.len(Con{b, ys}) == 1n+j : Nat}, Laws.Octets(s)))
  %el : Laws.Both({Con{b, Btc.cat(ys, s)} == Con{b, Btc.cat(ys, s)} : List<&2, Nat>}, Laws.Both({Btc.len(Con{b, ys}) == 1n+_ : Nat}, Laws.Octets(s)))
  ({==}, ({==}, os))

def cn_bytes.cons(m: Maybe<&2, Btc.Got<List<&2, Nat>>>, +j: Nat, +b: Nat, +t: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +em: {Btc.rbytes(j, t) == m : Maybe<&2, Btc.Got<List<&2, Nat>>>},
  +e: {Btc.rbytes.cons(b, m) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}, ih: @ys:List<&2, Nat> -> @s:List<&2, Nat> -> {Btc.rbytes(j, t) == G(List<&2, Nat>, ys, s) : Maybe<&2, Btc.Got<List<&2, Nat>>>} -> CB(j, t, ys, s)) -> CB(1n+j, Con{b, t}, xs, r):
  match m:
    case None{}:
      Empty.absurd(CB(1n+j, Con{b, t}, xs, r), none_some(Btc.Got<List<&2, Nat>>, Btc.Got{xs, r}, e))
    case Some{Btc.Got{+ys, +s}}:
      %got_val(List<&2, Nat>, Nil{}, Con{b, ys}, s, xs, r, e) : CB(1n+j, Con{b, t}, _, r)
      %got_rest(List<&2, Nat>, Nil{}, Con{b, ys}, s, xs, r, e) : CB(1n+j, Con{b, t}, Con{b, ys}, _)
      cn_bytes.build(j, b, t, ys, s, ih(ys, s, em))

def cn_bytes(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rbytes(n, bs) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> CB(n, bs, xs, r):
  match n bs:
    case 0n _:
      %got_val(List<&2, Nat>, Nil{}, Nil{}, bs, xs, r, e) : CB(0n, bs, _, r)
      %got_rest(List<&2, Nat>, Nil{}, Nil{}, bs, xs, r, e) : CB(0n, bs, Nil{}, _)
      ({==}, ({==}, o))
    case 1n+j Nil{}:
      Empty.absurd(CB(1n+j, Nil{}, xs, r), none_some(Btc.Got<List<&2, Nat>>, Btc.Got{xs, r}, e))
    case 1n+j Con{+b, +t}:
      (+hb, +ot) = o
      cn_bytes.cons(Btc.rbytes(j, t), j, b, t, xs, r, {==}, e, +ys => +s => +es => cn_bytes(j, t, ys, s, ot, es))

def CVB(+bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))

def cn_vb.fin2(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +cb: CB(n, r1, xs, r)) -> CVB(bs, xs, r):
  (+e1, +rest) = cb
  (+el, +os) = rest
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varint(n), r1), eb) : Laws.Both({_ == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(xs, r), e1) : Laws.Both({Btc.cat(Btc.varint(n), _) == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))
  %el : Laws.Both({Btc.cat(Btc.varint(_), Btc.cat(xs, r)) == Btc.cat(Btc.varbytes(xs), r) : List<&2, Nat>}, Laws.Octets(r))
  (ssoc(Btc.varint(Btc.len(xs)), xs, r), os)

def cn_vb.fin(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +cv: CV(bs, n, r1), +e2: {Btc.rbytes(n, r1) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> CVB(bs, xs, r):
  (+eb, +o1) = cv
  cn_vb.fin2(bs, n, r1, xs, r, eb, cn_bytes(n, r1, xs, r, o1, e2))

def cn_varbytes(+bs: List<&2, Nat>, +xs: List<&2, Nat>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rvarbytes(bs) == G(List<&2, Nat>, xs, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> CVB(bs, xs, r):
  unbind(Nat, List<&2, Nat>, CVB(bs, xs, r), Btc.rvarint(bs), +u => r1 => Btc.rbytes(u, r1), Btc.Got{xs, r}, e,
    +n => +r1 => +e1 => +e2 => cn_vb.fin(bs, n, r1, xs, r, cn_varint(bs, n, r1, o, e1), e2))

# bs is the stack ws, then r, and ws has n items.
def CS(+n: Nat, +bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.stack(ws), r) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, ws) == n : Nat}, Laws.Octets(r)))

def cn_stack.b(+j: Nat, +bs: List<&2, Nat>, +x: List<&2, Nat>, +r1: List<&2, Nat>, +ys: List<&2, List<&2, Nat>>, +r2: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.varbytes(x), r1) : List<&2, Nat>},
  +cs: CS(j, r1, ys, r2), +e4: {Btc.give(List<&2, List<&2, Nat>>, Con{x, ys}, r2) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CS(1n+j, bs, ws, r):
  (+e1, +rest) = cs
  (+ec, +os) = rest
  %got_val(List<&2, List<&2, Nat>>, Nil{}, Con{x, ys}, r2, ws, r, e4) : CS(1n+j, bs, _, r)
  %got_rest(List<&2, List<&2, Nat>>, Nil{}, Con{x, ys}, r2, ws, r, e4) : CS(1n+j, bs, Con{x, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varbytes(x), r1), eb) :
    Laws.Both({_ == Btc.cat(Btc.cat(Btc.varbytes(x), Btc.stack(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, Con{x, ys}) == 1n+j : Nat}, Laws.Octets(r2)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.stack(ys), r2), e1) :
    Laws.Both({Btc.cat(Btc.varbytes(x), _) == Btc.cat(Btc.cat(Btc.varbytes(x), Btc.stack(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, Con{x, ys}) == 1n+j : Nat}, Laws.Octets(r2)))
  %ec :
    Laws.Both({Btc.cat(Btc.varbytes(x), Btc.cat(Btc.stack(ys), r2)) == Btc.cat(Btc.cat(Btc.varbytes(x), Btc.stack(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.count(List<&2, Nat>, Con{x, ys}) == 1n+_ : Nat}, Laws.Octets(r2)))
  (ssoc(Btc.varbytes(x), Btc.stack(ys), r2), ({==}, os))

def cn_stack.a(+j: Nat, +bs: List<&2, Nat>, +x: List<&2, Nat>, +r1: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +cv: CVB(bs, x, r1),
  +e2: {Btc.then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(j, r1), +xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2)) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>},
  ih: @c:List<&2, Nat> -> @ys:List<&2, List<&2, Nat>> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Btc.rstack(j, c) == G(List<&2, List<&2, Nat>>, ys, s) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>} -> CS(j, c, ys, s)) -> CS(1n+j, bs, ws, r):
  (+eb, +o1) = cv
  unbind(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, CS(1n+j, bs, ws, r), Btc.rstack(j, r1), +xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2), Btc.Got{ws, r}, e2,
    +ys => +r2 => +e3 => +e4 => cn_stack.b(j, bs, x, r1, ys, r2, ws, r, eb, ih(r1, ys, r2, o1, e3), e4))

def cn_stack(+n: Nat, +bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rstack(n, bs) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CS(n, bs, ws, r):
  match n:
    case 0n:
      %got_val(List<&2, List<&2, Nat>>, Nil{}, Nil{}, bs, ws, r, e) : CS(0n, bs, _, r)
      %got_rest(List<&2, List<&2, Nat>>, Nil{}, Nil{}, bs, ws, r, e) : CS(0n, bs, Nil{}, _)
      ({==}, ({==}, o))
    case 1n+j:
      unbind(List<&2, Nat>, List<&2, List<&2, Nat>>, CS(1n+j, bs, ws, r), Btc.rvarbytes(bs), +x => r1 => Btc.then(List<&2, List<&2, Nat>>, List<&2, List<&2, Nat>>, Btc.rstack(j, r1), +xs => r2 => Btc.give(List<&2, List<&2, Nat>>, Con{x, xs}, r2)), Btc.Got{ws, r}, e,
        +x => +r1 => +e1 => +e2 => cn_stack.a(j, bs, x, r1, ws, r, cn_varbytes(bs, x, r1, o, e1), e2, +c => +ys => +s => +oc => +ec => cn_stack(j, c, ys, s, oc, ec)))

def CW(+bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))

def cn_w.b(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +cs: CS(n, r1, ws, r)) -> CW(bs, ws, r):
  (+e1, +rest) = cs
  (+ec, +os) = rest
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varint(n), r1), eb) : Laws.Both({_ == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.stack(ws), r), e1) : Laws.Both({Btc.cat(Btc.varint(n), _) == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))
  %ec : Laws.Both({Btc.cat(Btc.varint(_), Btc.cat(Btc.stack(ws), r)) == Btc.cat(Btc.witness(ws), r) : List<&2, Nat>}, Laws.Octets(r))
  (ssoc(Btc.varint(Btc.count(List<&2, Nat>, ws)), Btc.stack(ws), r), os)

def cn_w.a(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +cv: CV(bs, n, r1), +e2: {Btc.rstack(n, r1) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CW(bs, ws, r):
  (+eb, +o1) = cv
  cn_w.b(bs, n, r1, ws, r, eb, cn_stack(n, r1, ws, r, o1, e2))

def cn_witness(+bs: List<&2, Nat>, +ws: List<&2, List<&2, Nat>>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rwitness(bs) == G(List<&2, List<&2, Nat>>, ws, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>}) -> CW(bs, ws, r):
  unbind(Nat, List<&2, List<&2, Nat>>, CW(bs, ws, r), Btc.rvarint(bs), +u => r1 => Btc.rstack(u, r1), Btc.Got{ws, r}, e,
    +n => +r1 => +e1 => +e2 => cn_w.a(bs, n, r1, ws, r, cn_varint(bs, n, r1, o, e1), e2))


def assoc3(+a: List<&2, Nat>, +b: List<&2, Nat>, +c: List<&2, Nat>, +r: List<&2, Nat>) -> {Btc.cat(a, Btc.cat(b, Btc.cat(c, r))) == Btc.cat(Btc.cat(a, Btc.cat(b, c)), r) : List<&2, Nat>}:
  %ssoc(a, Btc.cat(b, c), r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, r))) == _ : List<&2, Nat>}
  %ssoc(b, c, r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, r))) == Btc.cat(a, _) : List<&2, Nat>}
  {==}

def assoc4(+a: List<&2, Nat>, +b: List<&2, Nat>, +c: List<&2, Nat>, +d: List<&2, Nat>, +r: List<&2, Nat>) -> {Btc.cat(a, Btc.cat(b, Btc.cat(c, Btc.cat(d, r)))) == Btc.cat(Btc.cat(a, Btc.cat(b, Btc.cat(c, d))), r) : List<&2, Nat>}:
  %ssoc(a, Btc.cat(b, Btc.cat(c, d)), r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, Btc.cat(d, r)))) == _ : List<&2, Nat>}
  %assoc3(b, c, d, r) : {Btc.cat(a, Btc.cat(b, Btc.cat(c, Btc.cat(d, r)))) == Btc.cat(a, _) : List<&2, Nat>}
  {==}

# bs is the input i, then r, and i carries no witness.
def CI(+bs: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.txin(i), r) : List<&2, Nat>}, Laws.Both({strip.one(i) == i : Btc.TxIn}, Laws.Octets(r)))

def cn_txin.s4(+bs: List<&2, Nat>, +a: List<&2, Nat>, +b: Nat, +c: List<&2, Nat>, +d: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +r4: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(a, r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.le(4n, b), r2) : List<&2, Nat>}, +e3: {r2 == Btc.cat(Btc.varbytes(c), r3) : List<&2, Nat>},
  +cl: CNLE(4n, r3, d, r4), +e5: {Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e4, +rest) = cl
  (+hd, +o4) = rest
  %got_val(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4, i, r, e5) : CI(bs, _, r)
  %got_rest(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, r4, i, r, e5) : CI(bs, Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(a, r1), e1) : Laws.Both({_ == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.le(4n, b), r2), e2) : Laws.Both({Btc.cat(a, _) == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.varbytes(c), r3), e3) : Laws.Both({Btc.cat(a, Btc.cat(Btc.le(4n, b), _)) == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r3, Btc.cat(Btc.le(4n, d), r4), e4) : Laws.Both({Btc.cat(a, Btc.cat(Btc.le(4n, b), Btc.cat(Btc.varbytes(c), _))) == Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}), r4) : List<&2, Nat>}, Laws.Both({strip.one(Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}}) == Btc.TxIn{Btc.OutPoint{a, b}, c, d, Nil{}} : Btc.TxIn}, Laws.Octets(r4)))
  (assoc4(a, Btc.le(4n, b), Btc.varbytes(c), Btc.le(4n, d), r4), ({==}, o4))

def cn_txin.s3(+bs: List<&2, Nat>, +a: List<&2, Nat>, +b: Nat, +c: List<&2, Nat>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(a, r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.le(4n, b), r2) : List<&2, Nat>}, +cv: CVB(r2, c, r3),
  +e: {Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, seq, Nil{}}, r4)) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e3, +o3) = cv
  unbind(Nat, Btc.TxIn, CI(bs, i, r), Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, c, seq, Nil{}}, r4), Btc.Got{i, r}, e,
    +d => +r4 => +ea => +eb => cn_txin.s4(bs, a, b, c, d, r1, r2, r3, r4, i, r, e1, e2, e3, cn_le(4n, r3, d, r4, o3, ea), eb))

def cn_txin.s2(+bs: List<&2, Nat>, +a: List<&2, Nat>, +b: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>, +e1: {bs == Btc.cat(a, r1) : List<&2, Nat>}, +cl: CNLE(4n, r1, b, r2),
  +e: {Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, script, seq, Nil{}}, r4))) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e2, +rest) = cl
  (+hb, +o2) = rest
  unbind(List<&2, Nat>, Btc.TxIn, CI(bs, i, r), Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, b}, script, seq, Nil{}}, r4)), Btc.Got{i, r}, e,
    +c => +r3 => +ea => +eb => cn_txin.s3(bs, a, b, c, r1, r2, r3, i, r, e1, e2, cn_varbytes(r2, c, r3, o2, ea), eb))

def cn_txin.s1(+bs: List<&2, Nat>, +a: List<&2, Nat>, +r1: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>, +cb: CB(32n, bs, a, r1),
  +e: {Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r1), +vout => +r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, vout}, script, seq, Nil{}}, r4)))) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  (+e1, +rest) = cb
  (+el, +o1) = rest
  unbind(Nat, Btc.TxIn, CI(bs, i, r), Btc.rle(4n, r1), +vout => +r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{a, vout}, script, seq, Nil{}}, r4))), Btc.Got{i, r}, e,
    +b => +r2 => +ea => +eb => cn_txin.s2(bs, a, b, r1, r2, i, r, e1, cn_le(4n, r1, b, r2, o1, ea), eb))

def cn_txin(+bs: List<&2, Nat>, +i: Btc.TxIn, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rtxin(bs) == G(Btc.TxIn, i, r) : Maybe<&2, Btc.Got<Btc.TxIn>>}) -> CI(bs, i, r):
  unbind(List<&2, Nat>, Btc.TxIn, CI(bs, i, r), Btc.rbytes(32n, bs), +txid => +r1 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r1), +vout => +r2 => Btc.then(List<&2, Nat>, Btc.TxIn, Btc.rvarbytes(r2), +script => +r3 => Btc.then(Nat, Btc.TxIn, Btc.rle(4n, r3), +seq => +r4 => Btc.give(Btc.TxIn, Btc.TxIn{Btc.OutPoint{txid, vout}, script, seq, Nil{}}, r4)))), Btc.Got{i, r}, e,
    +a => +r1 => +ea => +eb => cn_txin.s1(bs, a, r1, i, r, cn_bytes(32n, bs, a, r1, o, ea), eb))

def CO(+bs: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.txout(y), r) : List<&2, Nat>}, Laws.Octets(r))

def cn_txout.s3(+bs: List<&2, Nat>, +a: Nat, +b: Nat, +c: List<&2, Nat>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.le(4n, a), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.le(4n, b), r2) : List<&2, Nat>}, +cv: CVB(r2, c, r3),
  +e: {Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, r3) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  (+e3, +o3) = cv
  %got_val(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, Btc.TxOut{Btc.Sats{b, a}, c}, r3, y, r, e) : CO(bs, _, r)
  %got_rest(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, c}, Btc.TxOut{Btc.Sats{b, a}, c}, r3, y, r, e) : CO(bs, Btc.TxOut{Btc.Sats{b, a}, c}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.le(4n, a), r1), e1) : Laws.Both({_ == Btc.cat(Btc.txout(Btc.TxOut{Btc.Sats{b, a}, c}), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.le(4n, b), r2), e2) : Laws.Both({Btc.cat(Btc.le(4n, a), _) == Btc.cat(Btc.txout(Btc.TxOut{Btc.Sats{b, a}, c}), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.varbytes(c), r3), e3) : Laws.Both({Btc.cat(Btc.le(4n, a), Btc.cat(Btc.le(4n, b), _)) == Btc.cat(Btc.txout(Btc.TxOut{Btc.Sats{b, a}, c}), r3) : List<&2, Nat>}, Laws.Octets(r3))
  (assoc3(Btc.le(4n, a), Btc.le(4n, b), Btc.varbytes(c), r3), o3)

def cn_txout.s2(+bs: List<&2, Nat>, +a: Nat, +b: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>, +e1: {bs == Btc.cat(Btc.le(4n, a), r1) : List<&2, Nat>}, +cl: CNLE(4n, r1, b, r2),
  +e: {Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, script}, r3)) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  (+e2, +rest) = cl
  (+hb, +o2) = rest
  unbind(List<&2, Nat>, Btc.TxOut, CO(bs, y, r), Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{b, a}, script}, r3), Btc.Got{y, r}, e,
    +c => +r3 => +ea => +eb => cn_txout.s3(bs, a, b, c, r1, r2, r3, y, r, e1, e2, cn_varbytes(r2, c, r3, o2, ea), eb))

def cn_txout.s1(+bs: List<&2, Nat>, +a: Nat, +r1: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>, +cl: CNLE(4n, bs, a, r1),
  +e: {Btc.then(Nat, Btc.TxOut, Btc.rle(4n, r1), +hi => +r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, a}, script}, r3))) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  (+e1, +rest) = cl
  (+ha, +o1) = rest
  unbind(Nat, Btc.TxOut, CO(bs, y, r), Btc.rle(4n, r1), +hi => +r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, a}, script}, r3)), Btc.Got{y, r}, e,
    +b => +r2 => +ea => +eb => cn_txout.s2(bs, a, b, r1, r2, y, r, e1, cn_le(4n, r1, b, r2, o1, ea), eb))

def cn_txout(+bs: List<&2, Nat>, +y: Btc.TxOut, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rtxout(bs) == G(Btc.TxOut, y, r) : Maybe<&2, Btc.Got<Btc.TxOut>>}) -> CO(bs, y, r):
  unbind(Nat, Btc.TxOut, CO(bs, y, r), Btc.rle(4n, bs), +lo => +r1 => Btc.then(Nat, Btc.TxOut, Btc.rle(4n, r1), +hi => +r2 => Btc.then(List<&2, Nat>, Btc.TxOut, Btc.rvarbytes(r2), +script => +r3 => Btc.give(Btc.TxOut, Btc.TxOut{Btc.Sats{hi, lo}, script}, r3))), Btc.Got{y, r}, e,
    +a => +r1 => +ea => +eb => cn_txout.s1(bs, a, r1, y, r, cn_le(4n, bs, a, r1, o, ea), eb))


# bs is the inputs xs, then r; there are n of them, and none carries a witness.
def CIS(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.ins(xs), r) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, xs) == n : Nat}, Laws.Both({strip(xs) == xs : List<&2, Btc.TxIn>}, Laws.Octets(r))))

def cn_ins.b(+j: Nat, +bs: List<&2, Nat>, +x: Btc.TxIn, +r1: List<&2, Nat>, +ys: List<&2, Btc.TxIn>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.txin(x), r1) : List<&2, Nat>},
  +es: {strip.one(x) == x : Btc.TxIn}, +cs: CIS(j, r1, ys, r2), +e: {Btc.give(List<&2, Btc.TxIn>, Con{x, ys}, r2) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CIS(1n+j, bs, xs, r):
  (+e1, +rest) = cs
  (+ec, +rest2) = rest
  (+ess, +os) = rest2
  %got_val(List<&2, Btc.TxIn>, Nil{}, Con{x, ys}, r2, xs, r, e) : CIS(1n+j, bs, _, r)
  %got_rest(List<&2, Btc.TxIn>, Nil{}, Con{x, ys}, r2, xs, r, e) : CIS(1n+j, bs, Con{x, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.txin(x), r1), eb) : Laws.Both({_ == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+j : Nat}, Laws.Both({Con{strip.one(x), strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.ins(ys), r2), e1) : Laws.Both({Btc.cat(Btc.txin(x), _) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+j : Nat}, Laws.Both({Con{strip.one(x), strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %ec : Laws.Both({Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(ys), r2)) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+_ : Nat}, Laws.Both({Con{strip.one(x), strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %Equal.sym(Btc.TxIn, strip.one(x), x, es) : Laws.Both({Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(ys), r2)) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+Btc.count(Btc.TxIn, ys) : Nat}, Laws.Both({Con{_, strip(ys)} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Btc.TxIn>, strip(ys), ys, ess) : Laws.Both({Btc.cat(Btc.txin(x), Btc.cat(Btc.ins(ys), r2)) == Btc.cat(Btc.cat(Btc.txin(x), Btc.ins(ys)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxIn, ys) == 1n+Btc.count(Btc.TxIn, ys) : Nat}, Laws.Both({Con{x, _} == Con{x, ys} : List<&2, Btc.TxIn>}, Laws.Octets(r2))))
  (ssoc(Btc.txin(x), Btc.ins(ys), r2), ({==}, ({==}, os)))

def cn_ins.a(+j: Nat, +bs: List<&2, Nat>, +x: Btc.TxIn, +r1: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +ci: CI(bs, x, r1),
  +e: {Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(j, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{x, ys}, r2)) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>},
  ih: @c:List<&2, Nat> -> @ys:List<&2, Btc.TxIn> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Btc.rins(j, c) == G(List<&2, Btc.TxIn>, ys, s) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>} -> CIS(j, c, ys, s)) -> CIS(1n+j, bs, xs, r):
  (+eb, +rest) = ci
  (+es, +o1) = rest
  unbind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, CIS(1n+j, bs, xs, r), Btc.rins(j, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{x, ys}, r2), Btc.Got{xs, r}, e,
    +ys => +r2 => +ea => +ec => cn_ins.b(j, bs, x, r1, ys, r2, xs, r, eb, es, ih(r1, ys, r2, o1, ea), ec))

def cn_ins(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rins(n, bs) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CIS(n, bs, xs, r):
  match n:
    case 0n:
      %got_val(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CIS(0n, bs, _, r)
      %got_rest(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CIS(0n, bs, Nil{}, _)
      ({==}, ({==}, ({==}, o)))
    case 1n+j:
      unbind(Btc.TxIn, List<&2, Btc.TxIn>, CIS(1n+j, bs, xs, r), Btc.rtxin(bs), +x => +r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rins(j, r), +xs => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{x, xs}, r2)), Btc.Got{xs, r}, e,
        +x => +r1 => +ea => +eb => cn_ins.a(j, bs, x, r1, xs, r, cn_txin(bs, x, r1, o, ea), eb, +c => +ys => +s => +oc => +ec => cn_ins(j, c, ys, s, oc, ec)))

def COS(+n: Nat, +bs: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.outs(ys), r) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxOut, ys) == n : Nat}, Laws.Octets(r)))

def cn_outs.b(+j: Nat, +bs: List<&2, Nat>, +y: Btc.TxOut, +r1: List<&2, Nat>, +zs: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>, +eb: {bs == Btc.cat(Btc.txout(y), r1) : List<&2, Nat>},
  +cs: COS(j, r1, zs, r2), +e: {Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2) == G(List<&2, Btc.TxOut>, ys, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}) -> COS(1n+j, bs, ys, r):
  (+e1, +rest) = cs
  (+ec, +os) = rest
  %got_val(List<&2, Btc.TxOut>, Nil{}, Con{y, zs}, r2, ys, r, e) : COS(1n+j, bs, _, r)
  %got_rest(List<&2, Btc.TxOut>, Nil{}, Con{y, zs}, r2, ys, r, e) : COS(1n+j, bs, Con{y, zs}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.txout(y), r1), eb) : Laws.Both({_ == Btc.cat(Btc.cat(Btc.txout(y), Btc.outs(zs)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxOut, zs) == 1n+j : Nat}, Laws.Octets(r2)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.outs(zs), r2), e1) : Laws.Both({Btc.cat(Btc.txout(y), _) == Btc.cat(Btc.cat(Btc.txout(y), Btc.outs(zs)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxOut, zs) == 1n+j : Nat}, Laws.Octets(r2)))
  %ec : Laws.Both({Btc.cat(Btc.txout(y), Btc.cat(Btc.outs(zs), r2)) == Btc.cat(Btc.cat(Btc.txout(y), Btc.outs(zs)), r2) : List<&2, Nat>}, Laws.Both({1n+Btc.count(Btc.TxOut, zs) == 1n+_ : Nat}, Laws.Octets(r2)))
  (ssoc(Btc.txout(y), Btc.outs(zs), r2), ({==}, os))

def cn_outs.a(+j: Nat, +bs: List<&2, Nat>, +y: Btc.TxOut, +r1: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>, +co: CO(bs, y, r1),
  +e: {Btc.then(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(j, r1), +zs => +r2 => Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2)) == G(List<&2, Btc.TxOut>, ys, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>},
  ih: @c:List<&2, Nat> -> @zs:List<&2, Btc.TxOut> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Btc.routs(j, c) == G(List<&2, Btc.TxOut>, zs, s) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>} -> COS(j, c, zs, s)) -> COS(1n+j, bs, ys, r):
  (+eb, +o1) = co
  unbind(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, COS(1n+j, bs, ys, r), Btc.routs(j, r1), +zs => +r2 => Btc.give(List<&2, Btc.TxOut>, Con{y, zs}, r2), Btc.Got{ys, r}, e,
    +zs => +r2 => +ea => +ec => cn_outs.b(j, bs, y, r1, zs, r2, ys, r, eb, ih(r1, zs, r2, o1, ea), ec))

def cn_outs(+n: Nat, +bs: List<&2, Nat>, +ys: List<&2, Btc.TxOut>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.routs(n, bs) == G(List<&2, Btc.TxOut>, ys, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxOut>>>}) -> COS(n, bs, ys, r):
  match n:
    case 0n:
      %got_val(List<&2, Btc.TxOut>, Nil{}, Nil{}, bs, ys, r, e) : COS(0n, bs, _, r)
      %got_rest(List<&2, Btc.TxOut>, Nil{}, Nil{}, bs, ys, r, e) : COS(0n, bs, Nil{}, _)
      ({==}, ({==}, o))
    case 1n+j:
      unbind(Btc.TxOut, List<&2, Btc.TxOut>, COS(1n+j, bs, ys, r), Btc.rtxout(bs), +x => +r => Btc.then(List<&2, Btc.TxOut>, List<&2, Btc.TxOut>, Btc.routs(j, r), +xs => +r2 => Btc.give(List<&2, Btc.TxOut>, Con{x, xs}, r2)), Btc.Got{ys, r}, e,
        +y => +r1 => +ea => +eb => cn_outs.a(j, bs, y, r1, ys, r, cn_txout(bs, y, r1, o, ea), eb, +c => +zs => +s => +oc => +ec => cn_outs(j, c, zs, s, oc, ec)))

# bs is the witnesses of xs, then r, and xs differs from xs0 only in witnesses.
def CWS(+xs0: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>) -> Data:
  Laws.Both({bs == Btc.cat(Btc.witnesses(xs), r) : List<&2, Nat>}, Laws.Both({Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat}, Laws.Octets(r))))

def cn_wits.b(+txid: List<&2, Nat>, +vout: Nat, +s: List<&2, Nat>, +q: Nat, +w0: List<&2, List<&2, Nat>>, +t: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +w: List<&2, List<&2, Nat>>, +r1: List<&2, Nat>, +ys: List<&2, Btc.TxIn>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>,
  +eb: {bs == Btc.cat(Btc.witness(w), r1) : List<&2, Nat>}, +cw: CWS(t, r1, ys, r2), +e: {Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r):
  (+e1, +rest) = cw
  (+ei, +rest2) = rest
  (+ec, +os) = rest2
  %got_val(List<&2, Btc.TxIn>, Nil{}, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2, xs, r, e) : CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, _, r)
  %got_rest(List<&2, Btc.TxIn>, Nil{}, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2, xs, r, e) : CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.witness(w), r1), eb) : Laws.Both({_ == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.witnesses(ys), r2), e1) : Laws.Both({Btc.cat(Btc.witness(w), _) == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  %Equal.sym(List<&2, Nat>, Btc.ins(ys), Btc.ins(t), ei) : Laws.Both({Btc.cat(Btc.witness(w), Btc.cat(Btc.witnesses(ys), r2)) == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.cat(Btc.txin(Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}), _) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}) == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  %Equal.sym(Nat, Btc.count(Btc.TxIn, ys), Btc.count(Btc.TxIn, t), ec) : Laws.Both({Btc.cat(Btc.witness(w), Btc.cat(Btc.witnesses(ys), r2)) == Btc.cat(Btc.cat(Btc.witness(w), Btc.witnesses(ys)), r2) : List<&2, Nat>}, Laws.Both({Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) == Btc.ins(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : List<&2, Nat>}, Laws.Both({1n+_ == Btc.count(Btc.TxIn, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}) : Nat}, Laws.Octets(r2))))
  (ssoc(Btc.witness(w), Btc.witnesses(ys), r2), ({==}, ({==}, os)))

def cn_wits.a(+txid: List<&2, Nat>, +vout: Nat, +s: List<&2, Nat>, +q: Nat, +w0: List<&2, List<&2, Nat>>, +t: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +w: List<&2, List<&2, Nat>>, +r1: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +cw: CW(bs, w, r1),
  +e: {Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(t, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2)) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>},
  ih: @c:List<&2, Nat> -> @ys:List<&2, Btc.TxIn> -> @s2:List<&2, Nat> -> Laws.Octets(c) -> {Btc.rwits(t, c) == G(List<&2, Btc.TxIn>, ys, s2) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>} -> CWS(t, c, ys, s2)) -> CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r):
  (+eb, +o1) = cw
  unbind(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r), Btc.rwits(t, r1), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2), Btc.Got{xs, r}, e,
    +ys => +r2 => +ea => +ec => cn_wits.b(txid, vout, s, q, w0, t, bs, w, r1, ys, r2, xs, r, eb, ih(r1, ys, r2, o1, ea), ec))

def cn_wits(+xs0: List<&2, Btc.TxIn>, +bs: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rwits(xs0, bs) == G(List<&2, Btc.TxIn>, xs, r) : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}) -> CWS(xs0, bs, xs, r):
  match xs0:
    case Nil{}:
      %got_val(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CWS(Nil{}, bs, _, r)
      %got_rest(List<&2, Btc.TxIn>, Nil{}, Nil{}, bs, xs, r, e) : CWS(Nil{}, bs, Nil{}, _)
      ({==}, ({==}, ({==}, o)))
    case Con{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w0}, +t}:
      unbind(List<&2, List<&2, Nat>>, List<&2, Btc.TxIn>, CWS(Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w0}, t}, bs, xs, r), Btc.rwitness(bs), +w => +r => Btc.then(List<&2, Btc.TxIn>, List<&2, Btc.TxIn>, Btc.rwits(t, r), +ys => +r2 => Btc.give(List<&2, Btc.TxIn>, Con{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}, ys}, r2)), Btc.Got{xs, r}, e,
        +w => +r1 => +ea => +eb => cn_wits.a(txid, vout, s, q, w0, t, bs, w, r1, xs, r, cn_witness(bs, w, r1, o, ea), eb, +c => +ys => +s2 => +oc => +ec => cn_wits(t, c, ys, s2, oc, ec)))

# bs is the body of b, then r, and its inputs carry no witnesses.
def CBD(+bs: List<&2, Nat>, b: Btc.Body, +r: List<&2, Nat>) -> Data:
  match b:
    case Btc.Body{+xs, +ys}:
      Laws.Both({bs == Btc.cat(Btc.body(xs, ys), r) : List<&2, Nat>}, Laws.Both({strip(xs) == xs : List<&2, Btc.TxIn>}, Laws.Octets(r)))

def cn_body.s4(+bs: List<&2, Nat>, +n: Nat, +a: List<&2, Btc.TxIn>, +m: Nat, +ys: List<&2, Btc.TxOut>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +r4: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.ins(a), r2) : List<&2, Nat>}, +ec: {Btc.count(Btc.TxIn, a) == n : Nat}, +es: {strip(a) == a : List<&2, Btc.TxIn>},
  +e3: {r2 == Btc.cat(Btc.varint(m), r3) : List<&2, Nat>}, +co: COS(m, r3, ys, r4), +e: {Btc.give(Btc.Body, Btc.Body{a, ys}, r4) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e4, +rest) = co
  (+ed, +o4) = rest
  %got_val(Btc.Body, Btc.Body{a, ys}, Btc.Body{a, ys}, r4, b, r, e) : CBD(bs, _, r)
  %got_rest(Btc.Body, Btc.Body{a, ys}, Btc.Body{a, ys}, r4, b, r, e) : CBD(bs, Btc.Body{a, ys}, _)
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varint(n), r1), e1) : Laws.Both({_ == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.ins(a), r2), e2) : Laws.Both({Btc.cat(Btc.varint(n), _) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.varint(m), r3), e3) : Laws.Both({Btc.cat(Btc.varint(n), Btc.cat(Btc.ins(a), _)) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %Equal.sym(List<&2, Nat>, r3, Btc.cat(Btc.outs(ys), r4), e4) : Laws.Both({Btc.cat(Btc.varint(n), Btc.cat(Btc.ins(a), Btc.cat(Btc.varint(m), _))) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %ec : Laws.Both({Btc.cat(Btc.varint(_), Btc.cat(Btc.ins(a), Btc.cat(Btc.varint(m), Btc.cat(Btc.outs(ys), r4)))) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  %ed : Laws.Both({Btc.cat(Btc.varint(Btc.count(Btc.TxIn, a)), Btc.cat(Btc.ins(a), Btc.cat(Btc.varint(_), Btc.cat(Btc.outs(ys), r4)))) == Btc.cat(Btc.body(a, ys), r4) : List<&2, Nat>}, Laws.Both({strip(a) == a : List<&2, Btc.TxIn>}, Laws.Octets(r4)))
  (assoc4(Btc.varint(Btc.count(Btc.TxIn, a)), Btc.ins(a), Btc.varint(Btc.count(Btc.TxOut, ys)), Btc.outs(ys), r4), (es, o4))

def cn_body.s3(+bs: List<&2, Nat>, +n: Nat, +a: List<&2, Btc.TxIn>, +m: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +r3: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.ins(a), r2) : List<&2, Nat>}, +ec: {Btc.count(Btc.TxIn, a) == n : Nat}, +es: {strip(a) == a : List<&2, Btc.TxIn>},
  +cv: CV(r2, m, r3), +e: {Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4)) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e3, +o3) = cv
  unbind(List<&2, Btc.TxOut>, Btc.Body, CBD(bs, b, r), Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4), Btc.Got{b, r}, e,
    +ys => +r4 => +ea => +eb => cn_body.s4(bs, n, a, m, ys, r1, r2, r3, r4, b, r, e1, e2, ec, es, e3, cn_outs(m, r3, ys, r4, o3, ea), eb))

def cn_body.s2(+bs: List<&2, Nat>, +n: Nat, +a: List<&2, Btc.TxIn>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>, +e1: {bs == Btc.cat(Btc.varint(n), r1) : List<&2, Nat>}, +ci: CIS(n, r1, a, r2),
  +e: {Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4))) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e2, +rest) = ci
  (+ec, +rest2) = rest
  (+es, +o2) = rest2
  unbind(Nat, Btc.Body, CBD(bs, b, r), Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{a, ys}, r4)), Btc.Got{b, r}, e,
    +m => +r3 => +ea => +eb => cn_body.s3(bs, n, a, m, r1, r2, r3, b, r, e1, e2, ec, es, cn_varint(r2, m, r3, o2, ea), eb))

def cn_body.s1(+bs: List<&2, Nat>, +n: Nat, +r1: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>, +cv: CV(bs, n, r1),
  +e: {Btc.then(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(n, r1), +xs => +r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{xs, ys}, r4)))) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  (+e1, +o1) = cv
  unbind(List<&2, Btc.TxIn>, Btc.Body, CBD(bs, b, r), Btc.rins(n, r1), +xs => +r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{xs, ys}, r4))), Btc.Got{b, r}, e,
    +a => +r2 => +ea => +eb => cn_body.s2(bs, n, a, r1, r2, b, r, e1, cn_ins(n, r1, a, r2, o1, ea), eb))

def cn_body(+bs: List<&2, Nat>, +b: Btc.Body, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Btc.rbody(bs) == G(Btc.Body, b, r) : Maybe<&2, Btc.Got<Btc.Body>>}) -> CBD(bs, b, r):
  unbind(Nat, Btc.Body, CBD(bs, b, r), Btc.rvarint(bs), +n => +r1 => Btc.then(List<&2, Btc.TxIn>, Btc.Body, Btc.rins(n, r1), +xs => +r2 => Btc.then(Nat, Btc.Body, Btc.rvarint(r2), +m => +r3 => Btc.then(List<&2, Btc.TxOut>, Btc.Body, Btc.routs(m, r3), +ys => +r4 => Btc.give(Btc.Body, Btc.Body{xs, ys}, r4)))), Btc.Got{b, r}, e,
    +n => +r1 => +ea => +eb => cn_body.s1(bs, n, r1, b, r, cn_varint(bs, n, r1, o, ea), eb))

def rt_tx(+tx: Btc.Tx, +ok: Laws.Valid(tx)) -> {Btc.parse(Btc.serialize(tx)) == Some{tx} : Maybe<&2, Btc.Tx>}:
  match tx:
    case Btc.Tx{+v, Nil{}, +ys, +lt}:
      Empty.absurd({Btc.parse(Btc.serialize(Btc.Tx{v, Nil{}, ys, lt})) == Some{Btc.Tx{v, Nil{}, ys, lt}} : Maybe<&2, Btc.Tx>}, ok)
    case Btc.Tx{+v, Con{+x, +xs}, +ys, +lt}:
      (+hv, +h1) = ok
      (+hl, +h2) = h1
      (+hi, +h3) = h2
      (+hc, +h4) = h3
      (+ho, +hd) = h4
      rt_form(Btc.segwit(Con{x, xs}), v, x, xs, ys, lt, hv, hl, hi, hc, ho, hd, {==})

def Laws.roundtrip(tx, ok):
  rt_tx(tx, ok)

def segwit_strip(+xs: List<&2, Btc.TxIn>) -> {Btc.segwit(strip(xs)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{Btc.TxIn{+p, +s, +q, +w}, +t}:
      segwit_strip(t)

def no_wit(+xs: List<&2, Btc.TxIn>, +es: {strip(xs) == xs : List<&2, Btc.TxIn>}) -> {Btc.segwit(xs) == False{} : Bool}:
  %es : {Btc.segwit(_) == False{} : Bool}
  segwit_strip(xs)

# Bodies agree when the inputs agree apart from witnesses.
def body_eq(+xs: List<&2, Btc.TxIn>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +ei: {Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, +ec: {Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat}) ->
  {Btc.body(xs, ys) == Btc.body(xs0, ys) : List<&2, Nat>}:
  %ei : {Btc.body(xs, ys) == Btc.cat(Btc.varint(Btc.count(Btc.TxIn, xs0)), Btc.cat(_, Btc.cat(Btc.varint(Btc.count(Btc.TxOut, ys)), Btc.outs(ys)))) : List<&2, Nat>}
  %ec : {Btc.body(xs, ys) == Btc.cat(Btc.varint(_), Btc.cat(Btc.ins(xs), Btc.cat(Btc.varint(Btc.count(Btc.TxOut, ys)), Btc.outs(ys)))) : List<&2, Nat>}
  {==}

def canon.leg.d(+v: Nat, +r: List<&2, Nat>, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +lt: Nat, +tx: Btc.Tx,
  +eb: {r == Btc.cat(Btc.body(Con{x, xs}, ys), r2) : List<&2, Nat>}, +es: {strip(Con{x, xs}) == Con{x, xs} : List<&2, Btc.TxIn>},
  +cl: CNLE(4n, r2, lt, Nil{}), +h: {Some{Btc.Tx{v, Con{x, xs}, ys, lt}} == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  (+el, +rest) = cl
  %some_inj(Btc.Tx, tx, Btc.Tx{v, Con{x, xs}, ys, lt}, tx, h) : {Btc.serialize(_) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}
  %Equal.sym(Bool, Btc.segwit(Con{x, xs}), False{}, no_wit(Con{x, xs}, es)) : {Btc.serialize.form(_, Btc.Tx{v, Con{x, xs}, ys, lt}) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r, Btc.cat(Btc.body(Con{x, xs}, ys), r2), eb) : {Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), Btc.le(4n, lt))) == Btc.cat(Btc.le(4n, v), _) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.le(4n, lt), Nil{}), el) : {Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), Btc.le(4n, lt))) == Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), _)) : List<&2, Nat>}
  %MList.append_nil_sym(&2, Nat, Btc.le(4n, lt)) : {Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), Btc.le(4n, lt))) == Btc.cat(Btc.le(4n, v), Btc.cat(Btc.body(Con{x, xs}, ys), _)) : List<&2, Nat>}
  {==}

def canon.leg.c(+v: Nat, +r: List<&2, Nat>, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +lt: Nat, +tx: Btc.Tx, +cb: CBD(r, Btc.Body{Con{x, xs}, ys}, r2),
  +em: {Btc.rle(4n, r2) == G(Nat, lt, Nil{}) : Maybe<&2, Btc.Got<Nat>>}, +h: {Some{Btc.Tx{v, Con{x, xs}, ys, lt}} == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  (+eb, +rest) = cb
  (+es, +o2) = rest
  canon.leg.d(v, r, x, xs, ys, r2, lt, tx, eb, es, cn_le(4n, r2, lt, Nil{}, o2, em), h)

def canon.leg.b(m: Maybe<&2, Btc.Got<Nat>>, +v: Nat, +r: List<&2, Nat>, +x: Btc.TxIn, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +tx: Btc.Tx, +cb: CBD(r, Btc.Body{Con{x, xs}, ys}, r2),
  +em: {Btc.rle(4n, r2) == m : Maybe<&2, Btc.Got<Nat>>}, +h: {Btc.final(v, Con{x, xs}, ys, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+lt, Nil{}}}:
      canon.leg.c(v, r, x, xs, ys, r2, lt, tx, cb, em, h)
    case Some{Btc.Got{+lt, Con{+b, +bs}}}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))

def canon.leg.a(m: Maybe<&2, Btc.Got<Btc.Body>>, +v: Nat, +r: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(r), +em: {Btc.rbody(r) == m : Maybe<&2, Btc.Got<Btc.Body>>},
  +h: {Btc.rlegacy(v, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{Btc.Body{Nil{}, +ys}, +r2}}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{Btc.Body{Con{+x, +xs}, +ys}, +r2}}:
      canon.leg.b(Btc.rle(4n, r2), v, r, x, xs, ys, r2, tx, cn_body(r, Btc.Body{Con{x, xs}, ys}, r2, o, em), {==}, h)

def canon.leg(+v: Nat, +r: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(r), +h: {Btc.rlegacy(v, Btc.rbody(r)) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  canon.leg.a(Btc.rbody(r), v, r, tx, o, {==}, h)

def canon.sw.f(+v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r3: List<&2, Nat>, +lt: Nat, +tx: Btc.Tx,
  +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>}, +ew: {r2 == Btc.cat(Btc.witnesses(xs), r3) : List<&2, Nat>},
  +ei: {Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, +ecnt: {Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat},
  +ec: {Btc.segwit(xs) == True{} : Bool}, +cl: CNLE(4n, r3, lt, Nil{}), +h: {Some{Btc.Tx{v, xs, ys, lt}} == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  (+el, +rest) = cl
  %some_inj(Btc.Tx, tx, Btc.Tx{v, xs, ys, lt}, tx, h) : {Btc.serialize(_) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}
  %Equal.sym(Bool, Btc.segwit(xs), True{}, ec) : {Btc.serialize.form(_, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, t, Btc.cat(Btc.body(xs0, ys), r2), eb) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, _}}) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Btc.witnesses(xs), r3), ew) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(Btc.body(xs0, ys), _)}}) : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, r3, Btc.cat(Btc.le(4n, lt), Nil{}), el) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(Btc.body(xs0, ys), Btc.cat(Btc.witnesses(xs), _))}}) : List<&2, Nat>}
  %MList.append_nil_sym(&2, Nat, Btc.le(4n, lt)) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(Btc.body(xs0, ys), Btc.cat(Btc.witnesses(xs), _))}}) : List<&2, Nat>}
  %body_eq(xs, xs0, ys, ei, ecnt) : {Btc.serialize.form(True{}, Btc.Tx{v, xs, ys, lt}) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, Btc.cat(_, Btc.cat(Btc.witnesses(xs), Btc.le(4n, lt)))}}) : List<&2, Nat>}
  {==}

def canon.sw.e(m: Maybe<&2, Btc.Got<Nat>>, +v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r3: List<&2, Nat>, +tx: Btc.Tx,
  +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>}, +ew: {r2 == Btc.cat(Btc.witnesses(xs), r3) : List<&2, Nat>},
  +ei: {Btc.ins(xs) == Btc.ins(xs0) : List<&2, Nat>}, +ecnt: {Btc.count(Btc.TxIn, xs) == Btc.count(Btc.TxIn, xs0) : Nat},
  +ec: {Btc.segwit(xs) == True{} : Bool}, +o3: Laws.Octets(r3), +em: {Btc.rle(4n, r3) == m : Maybe<&2, Btc.Got<Nat>>},
  +h: {Btc.final(v, xs, ys, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+lt, Nil{}}}:
      canon.sw.f(v, t, xs0, ys, r2, xs, r3, lt, tx, eb, ew, ei, ecnt, ec, cn_le(4n, r3, lt, Nil{}, o3, em), h)
    case Some{Btc.Got{+lt, Con{+b, +bs}}}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))

def canon.sw.d(c: Bool, +v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +xs: List<&2, Btc.TxIn>, +r3: List<&2, Nat>, +tx: Btc.Tx,
  +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>}, +cw: CWS(xs0, r2, xs, r3), +ec: {Btc.segwit(xs) == c : Bool},
  +h: {Bool.pick(Maybe<&2, Btc.Tx>, c, Btc.final(v, xs, ys, Btc.rle(4n, r3)), None{}) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match c:
    case True{}:
      (+ew, +rest) = cw
      (+ei, +rest2) = rest
      (+ecnt, +o3) = rest2
      canon.sw.e(Btc.rle(4n, r3), v, t, xs0, ys, r2, xs, r3, tx, eb, ew, ei, ecnt, ec, o3, {==}, h)
    case False{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))

def canon.sw.c(m: Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>, +v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +tx: Btc.Tx, +eb: {t == Btc.cat(Btc.body(xs0, ys), r2) : List<&2, Nat>},
  +o2: Laws.Octets(r2), +em: {Btc.rwits(xs0, r2) == m : Maybe<&2, Btc.Got<List<&2, Btc.TxIn>>>}, +h: {Btc.rsegwit.wits(v, ys, m) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+xs, +r3}}:
      canon.sw.d(Btc.segwit(xs), v, t, xs0, ys, r2, xs, r3, tx, eb, cn_wits(xs0, r2, xs, r3, o2, em), {==}, h)

def canon.sw.b(+v: Nat, +t: List<&2, Nat>, +xs0: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +r2: List<&2, Nat>, +tx: Btc.Tx, +cb: CBD(t, Btc.Body{xs0, ys}, r2),
  +h: {Btc.rsegwit.wits(v, ys, Btc.rwits(xs0, r2)) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  (+eb, +rest) = cb
  (+es, +o2) = rest
  canon.sw.c(Btc.rwits(xs0, r2), v, t, xs0, ys, r2, tx, eb, o2, {==}, h)

def canon.sw.a(m: Maybe<&2, Btc.Got<Btc.Body>>, +v: Nat, +t: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(t), +em: {Btc.rbody(t) == m : Maybe<&2, Btc.Got<Btc.Body>>},
  +h: {Btc.rsegwit(v, m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), Con{0n, Con{1n, t}}) : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{Btc.Body{+xs0, +ys}, +r2}}:
      canon.sw.b(v, t, xs0, ys, r2, tx, cn_body(t, Btc.Body{xs0, ys}, r2, o, em), h)

def canon.form(+r: List<&2, Nat>, +v: Nat, +tx: Btc.Tx, +o: Laws.Octets(r), +h: {Btc.rtx.form(v, r) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == Btc.cat(Btc.le(4n, v), r) : List<&2, Nat>}:
  match r:
    case Nil{}:
      canon.leg(v, Nil{}, tx, o, h)
    case Con{0n, Nil{}}:
      canon.leg(v, Con{0n, Nil{}}, tx, o, h)
    case Con{0n, Con{0n, +t}}:
      canon.leg(v, Con{0n, Con{0n, t}}, tx, o, h)
    case Con{0n, Con{1n, +t}}:
      (+h0, +o1) = o
      (+h1, +ot) = o1
      canon.sw.a(Btc.rbody(t), v, t, tx, ot, {==}, h)
    case Con{0n, Con{2n+c, +t}}:
      canon.leg(v, Con{0n, Con{2n+c, t}}, tx, o, h)
    case Con{1n+c, +t}:
      canon.leg(v, Con{1n+c, t}, tx, o, h)

def canon.b(+bs: List<&2, Nat>, +v: Nat, +r: List<&2, Nat>, +tx: Btc.Tx, +c: CNLE(4n, bs, v, r), +h: {Btc.rtx.form(v, r) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == bs : List<&2, Nat>}:
  (+eb, +rest) = c
  (+hv, +o) = rest
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.le(4n, v), r), eb) : {Btc.serialize(tx) == _ : List<&2, Nat>}
  canon.form(r, v, tx, o, h)

def canon.a(m: Maybe<&2, Btc.Got<Nat>>, +bs: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(bs), +em: {Btc.rle(4n, bs) == m : Maybe<&2, Btc.Got<Nat>>}, +h: {Btc.rtx(m) == Some{tx} : Maybe<&2, Btc.Tx>}) ->
  {Btc.serialize(tx) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Btc.serialize(tx) == bs : List<&2, Nat>}, none_some(Btc.Tx, tx, h))
    case Some{Btc.Got{+v, +r}}:
      canon.b(bs, v, r, tx, cn_le(4n, bs, v, r, o, em), h)

def canon(+bs: List<&2, Nat>, +tx: Btc.Tx, +o: Laws.Octets(bs), +h: {Btc.parse(bs) == Some{tx} : Maybe<&2, Btc.Tx>}) -> {Btc.serialize(tx) == bs : List<&2, Nat>}:
  canon.a(Btc.rle(4n, bs), bs, tx, o, {==}, h)

def Laws.canonical(bs, tx, oct, h):
  canon(bs, tx, oct, h)

def at_mid(-A: Data, +pre: List<&2, A>, +x: A, +post: List<&2, A>) -> {Sig.at(A, List.append(&2, A, pre, Con{x, post}), Btc.count(A, pre)) == Some{x} : Maybe<&2, A>}:
  match pre:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      at_mid(A, t, x, post)

def at_mid_i(-A: Data, +pre: List<&2, A>, +x: A, +post: List<&2, A>, +i: Nat, +e: {Btc.count(A, pre) == i : Nat}) ->
  {Sig.at(A, List.append(&2, A, pre, Con{x, post}), i) == Some{x} : Maybe<&2, A>}:
  %e : {Sig.at(A, List.append(&2, A, pre, Con{x, post}), _) == Some{x} : Maybe<&2, A>}
  at_mid(A, pre, x, post)

def acp143.b(+x: Btc.TxIn, +o: Maybe<&2, Sig.Piece>, +b: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +lt: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat) ->
  {Sig.bip143.go(Some{x}, o, True{}, b, v, i1, lt, sc, a, t) == Sig.bip143.go(Some{x}, o, True{}, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  match x o:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} None{}:
      {==}
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Some{+op}:
      {==}

def acp143.a(+m1: Maybe<&2, Btc.TxIn>, +m2: Maybe<&2, Btc.TxIn>, +o: Maybe<&2, Sig.Piece>, +c: Bool, +x: Btc.TxIn, +b: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +lt: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat,
  +e1: {m1 == Some{x} : Maybe<&2, Btc.TxIn>}, +e2: {m2 == Some{x} : Maybe<&2, Btc.TxIn>}, +hc: {c == True{} : Bool}) ->
  {Sig.bip143.go(m1, o, c, b, v, i1, lt, sc, a, t) == Sig.bip143.go(m2, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  %Equal.sym(Maybe<&2, Btc.TxIn>, m1, Some{x}, e1) : {Sig.bip143.go(_, o, c, b, v, i1, lt, sc, a, t) == Sig.bip143.go(m2, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxIn>, m2, Some{x}, e2) : {Sig.bip143.go(Some{x}, o, c, b, v, i1, lt, sc, a, t) == Sig.bip143.go(_, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Bool, c, True{}, hc) : {Sig.bip143.go(Some{x}, o, _, b, v, i1, lt, sc, a, t) == Sig.bip143.go(Some{x}, o, c, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Bool, c, True{}, hc) : {Sig.bip143.go(Some{x}, o, True{}, b, v, i1, lt, sc, a, t) == Sig.bip143.go(Some{x}, o, _, b, v, i2, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
  acp143.b(x, o, b, v, i1, i2, lt, sc, a, t)

def Laws.acp_143(v, pre, pre2, x, post, post2, outs, lt, i, sc, a, t, e1, e2, h):
  acp143.a(Sig.at(Btc.TxIn, List.append(&2, Btc.TxIn, pre, Con{x, post}), i), Sig.at(Btc.TxIn, List.append(&2, Btc.TxIn, pre2, Con{x, post2}), i),
    Sig.outs143(Sig.base143(t), outs, i), Sig.acp(t), x, Sig.base143(t), v, List.append(&2, Btc.TxIn, pre, Con{x, post}), List.append(&2, Btc.TxIn, pre2, Con{x, post2}),
    lt, sc, a, t, at_mid_i(Btc.TxIn, pre, x, post, i, e1), at_mid_i(Btc.TxIn, pre2, x, post2, i, e2), h)

def acp341.b(+x: Btc.TxIn, +p: Btc.TxOut, +xx: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +b: Nat, +t: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat) ->
  {Sig.bip341.go(Some{x}, Some{p}, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(Some{x}, Some{p}, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}:
  match x p xx k:
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Btc.TxOut{+amt, +spk} None{} _:
      {==}
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Btc.TxOut{+amt, +spk} Some{Sig.Ext{+sp, +xp}} None{}:
      {==}
    case Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w} Btc.TxOut{+amt, +spk} Some{Sig.Ext{+sp, +xp}} Some{+bk}:
      {==}

def acp341.go(+m1: Maybe<&2, Btc.TxIn>, +m2: Maybe<&2, Btc.TxIn>, +q1: Maybe<&2, Btc.TxOut>, +q2: Maybe<&2, Btc.TxOut>, +x: Btc.TxIn, +p: Btc.TxOut, +xx: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +b: Nat, +t: Nat, +v: Nat,
  +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +e1: {m1 == Some{x} : Maybe<&2, Btc.TxIn>}, +e2: {m2 == Some{x} : Maybe<&2, Btc.TxIn>}, +e3: {q1 == Some{p} : Maybe<&2, Btc.TxOut>}, +e4: {q2 == Some{p} : Maybe<&2, Btc.TxOut>}) ->
  {Sig.bip341.go(m1, q1, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(m2, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}:
  %Equal.sym(Maybe<&2, Btc.TxIn>, m1, Some{x}, e1) : {Sig.bip341.go(_, q1, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(m2, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxIn>, m2, Some{x}, e2) : {Sig.bip341.go(Some{x}, q1, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(_, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxOut>, q1, Some{p}, e3) : {Sig.bip341.go(Some{x}, _, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(Some{x}, q2, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  %Equal.sym(Maybe<&2, Btc.TxOut>, q2, Some{p}, e4) : {Sig.bip341.go(Some{x}, Some{p}, xx, k, True{}, b, t, v, i1, outs, p1, lt, i) == Sig.bip341.go(Some{x}, _, xx, k, True{}, b, t, v, i2, outs, p2, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
  acp341.b(x, p, xx, k, b, t, v, i1, i2, outs, p1, p2, lt, i)

def acp341.ok(c: Bool, va: Bool, +x: Btc.TxIn, +p: Btc.TxOut, +b: Nat, +t: Nat, +v: Nat, +i1: List<&2, Btc.TxIn>, +i2: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>,
  +lt: Nat, +i: Nat, +ax: Maybe<&2, List<&2, Nat>>, +e1: {Sig.at(Btc.TxIn, i1, i) == Some{x} : Maybe<&2, Btc.TxIn>}, +e2: {Sig.at(Btc.TxIn, i2, i) == Some{x} : Maybe<&2, Btc.TxIn>},
  +e3: {Sig.at(Btc.TxOut, p1, i) == Some{p} : Maybe<&2, Btc.TxOut>}, +e4: {Sig.at(Btc.TxOut, p2, i) == Some{p} : Maybe<&2, Btc.TxOut>}, +hc: {c == True{} : Bool}) ->
  {Sig.bip341.ok(Bool.and(va, Bool.or(c, Nat.is_eq(Btc.count(Btc.TxIn, i1), Btc.count(Btc.TxOut, p1)))), c, b, t, v, i1, outs, p1, lt, i, ax) == Sig.bip341.ok(Bool.and(va, Bool.or(c, Nat.is_eq(Btc.count(Btc.TxIn, i2), Btc.count(Btc.TxOut, p2)))), c, b, t, v, i2, outs, p2, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}:
  match c va:
    case False{} _:
      Empty.absurd({Sig.bip341.ok(Bool.and(va, Bool.or(False{}, Nat.is_eq(Btc.count(Btc.TxIn, i1), Btc.count(Btc.TxOut, p1)))), False{}, b, t, v, i1, outs, p1, lt, i, ax) == Sig.bip341.ok(Bool.and(va, Bool.or(False{}, Nat.is_eq(Btc.count(Btc.TxIn, i2), Btc.count(Btc.TxOut, p2)))), False{}, b, t, v, i2, outs, p2, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, no(hc))
    case True{} False{}:
      {==}
    case True{} True{}:
      acp341.go(Sig.at(Btc.TxIn, i1, i), Sig.at(Btc.TxIn, i2, i), Sig.at(Btc.TxOut, p1, i), Sig.at(Btc.TxOut, p2, i), x, p, Sig.annex(ax), Sig.back341(b, outs, i),
        b, t, v, i1, i2, outs, p1, p2, lt, i, e1, e2, e3, e4)

def Laws.acp_341(v, pre, pre2, x, post, post2, ppre, ppre2, p, ppost, ppost2, outs, lt, i, t, ax, e1, e2, e3, e4, h):
  acp341.ok(Sig.acp(t), Sig.valid341(t), x, p, Nat.mod(t, 4n), t, v, List.append(&2, Btc.TxIn, pre, Con{x, post}), List.append(&2, Btc.TxIn, pre2, Con{x, post2}), outs,
    List.append(&2, Btc.TxOut, ppre, Con{p, ppost}), List.append(&2, Btc.TxOut, ppre2, Con{p, ppost2}), lt, i, ax,
    at_mid_i(Btc.TxIn, pre, x, post, i, e1), at_mid_i(Btc.TxIn, pre2, x, post2, i, e2),
    at_mid_i(Btc.TxOut, ppre, p, ppost, i, e3), at_mid_i(Btc.TxOut, ppre2, p, ppost2, i, e4), h)

# A numeral that differs from n gives no proof of equality.
def ne_lit(+a: Nat, +n: Nat, +e: {a == n : Nat}, +d: {Nat.is_eq(a, n) == False{} : Bool}) -> Empty:
  no(Equal.trans(Bool, False{}, Nat.is_eq(a, n), True{}, Equal.sym(Bool, Nat.is_eq(a, n), False{}, d),
    %e : {Nat.is_eq(a, _) == True{} : Bool}
    MNat.is_eq_refl(a)))

def none143.a(+b: Nat, +m: Maybe<&2, Btc.TxIn>, +c: Bool, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat,
  +eb: {b == 2n : Nat}) ->
  {Sig.bip143.go(m, Sig.outs143(b, outs, i), c, b, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(b, outs2, i), c, b, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b:
    case 2n:
      {==}
    case 0n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(0n, outs, i), c, 0n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(0n, outs2, i), c, 0n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 2n, eb, {==}))
    case 1n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(1n, outs, i), c, 1n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(1n, outs2, i), c, 1n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 2n, eb, {==}))
    case 3n+k:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(3n+k, outs, i), c, 3n+k, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(3n+k, outs2, i), c, 3n+k, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(3n+k, 2n, eb, {==}))

def Laws.none_143(v, ins, outs, outs2, lt, i, sc, a, t, h):
  none143.a(Sig.base143(t), Sig.at(Btc.TxIn, ins, i), Sig.acp(t), v, ins, outs, outs2, lt, i, sc, a, t, h)

def single143.a(+b: Nat, +m: Maybe<&2, Btc.TxIn>, +c: Bool, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +o: Btc.TxOut, +lt: Nat, +i: Nat, +sc: List<&2, Nat>, +a: Btc.Sats, +t: Nat,
  +eb: {b == 3n : Nat}, +e1: {Sig.at(Btc.TxOut, outs, i) == Some{o} : Maybe<&2, Btc.TxOut>}, +e2: {Sig.at(Btc.TxOut, outs2, i) == Some{o} : Maybe<&2, Btc.TxOut>}) ->
  {Sig.bip143.go(m, Sig.outs143(b, outs, i), c, b, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(b, outs2, i), c, b, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b:
    case 3n:
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs, i), Some{o}, e1) : {Sig.bip143.go(m, Sig.single2(_), c, 3n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.single2(Sig.at(Btc.TxOut, outs2, i)), c, 3n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs2, i), Some{o}, e2) : {Sig.bip143.go(m, Sig.single2(Some{o}), c, 3n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.single2(_), c, 3n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}
      {==}
    case 0n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(0n, outs, i), c, 0n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(0n, outs2, i), c, 0n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 3n, eb, {==}))
    case 1n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(1n, outs, i), c, 1n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(1n, outs2, i), c, 1n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 3n, eb, {==}))
    case 2n:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(2n, outs, i), c, 2n, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(2n, outs2, i), c, 2n, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(2n, 3n, eb, {==}))
    case 4n+k:
      Empty.absurd({Sig.bip143.go(m, Sig.outs143(4n+k, outs, i), c, 4n+k, v, ins, lt, sc, a, t) == Sig.bip143.go(m, Sig.outs143(4n+k, outs2, i), c, 4n+k, v, ins, lt, sc, a, t) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(4n+k, 3n, eb, {==}))

def Laws.single_143(v, ins, pre, pre2, o, post, post2, lt, i, sc, a, t, e1, e2, h):
  single143.a(Sig.base143(t), Sig.at(Btc.TxIn, ins, i), Sig.acp(t), v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}), List.append(&2, Btc.TxOut, pre2, Con{o, post2}), o,
    lt, i, sc, a, t, h, at_mid_i(Btc.TxOut, pre, o, post, i, e1), at_mid_i(Btc.TxOut, pre2, o, post2, i, e2))

# The outputs reach a BIP341 message only through front341, so equal fronts give equal messages.
def go_outs(+m: Maybe<&2, Btc.TxIn>, +p: Maybe<&2, Btc.TxOut>, +x: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +c: Bool, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +o1: List<&2, Btc.TxOut>, +o2: List<&2, Btc.TxOut>, +prevs: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +ef: {Sig.front341(b, o1) == Sig.front341(b, o2) : List<&2, Sig.Piece>}) ->
  {Sig.bip341.go(m, p, x, k, c, b, t, v, ins, o1, prevs, lt, i) == Sig.bip341.go(m, p, x, k, c, b, t, v, ins, o2, prevs, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}:
  match m p x k:
    case None{} _ _ _:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} None{} _ _:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} Some{Btc.TxOut{+amt, +spk}} None{} _:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} Some{Btc.TxOut{+amt, +spk}} Some{Sig.Ext{+sp, +xp}} None{}:
      {==}
    case Some{Btc.TxIn{Btc.OutPoint{+txid, +vout}, +s, +q, +w}} Some{Btc.TxOut{+amt, +spk}} Some{Sig.Ext{+sp, +xp}} Some{+bk}:
      %ef : {Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{amt, spk}}, Some{Sig.Ext{sp, xp}}, Some{bk}, c, b, t, v, ins, o1, prevs, lt, i) == Some{Sig.pcat([Sig.Raw{[0n, t]}, Sig.Raw{Btc.le(4n, v)}, Sig.Raw{Btc.le(4n, lt)}],
        Sig.pcat(Bool.pick(List<&2, Sig.Piece>, c, Nil{}, [Sig.Hashed{Sig.outpoints(ins)}, Sig.Hashed{Sig.amounts(prevs)}, Sig.Hashed{Sig.scripts(prevs)}, Sig.Hashed{Sig.sequences(ins)}]),
        Sig.pcat(_,
        Sig.pcat([Sig.Raw{[sp]}],
        Sig.pcat(Bool.pick(List<&2, Sig.Piece>, c,
            [Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(amt), Btc.cat(Btc.varbytes(spk), Btc.le(4n, q))))}],
            [Sig.Raw{Btc.le(4n, i)}]),
        Sig.pcat(xp, bk))))))} : Maybe<&2, List<&2, Sig.Piece>>}
      {==}

def none341.a(+b: Nat, +ok: Bool, +c: Bool, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +prevs: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat, +ax: Maybe<&2, List<&2, Nat>>,
  +eb: {b == 2n : Nat}) -> {Sig.bip341.ok(ok, c, b, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, b, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b ok:
    case 2n False{}:
      {==}
    case 2n True{}:
      go_outs(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Some{Nil{}}, c, 2n, t, v, ins, outs, outs2, prevs, lt, i, {==})
    case 0n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 0n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 0n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 2n, eb, {==}))
    case 1n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 1n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 1n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 2n, eb, {==}))
    case 3n+k _:
      Empty.absurd({Sig.bip341.ok(ok, c, 3n+k, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 3n+k, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(3n+k, 2n, eb, {==}))

def Laws.none_341(v, ins, outs, outs2, lt, i, prevs, t, ax, h):
  none341.a(Nat.mod(t, 4n), Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, prevs)))), Sig.acp(t), t, v, ins, outs, outs2, prevs, lt, i, ax, h)

def single341.a(+b: Nat, +ok: Bool, +c: Bool, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +outs2: List<&2, Btc.TxOut>, +o: Btc.TxOut, +prevs: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +ax: Maybe<&2, List<&2, Nat>>, +eb: {b == 3n : Nat}, +e1: {Sig.at(Btc.TxOut, outs, i) == Some{o} : Maybe<&2, Btc.TxOut>}, +e2: {Sig.at(Btc.TxOut, outs2, i) == Some{o} : Maybe<&2, Btc.TxOut>}) ->
  {Sig.bip341.ok(ok, c, b, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, b, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}:
  match b ok:
    case 3n False{}:
      {==}
    case 3n True{}:
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs, i), Some{o}, e1) :
        {Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(_)), c, 3n, t, v, ins, outs, prevs, lt, i) == Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(Sig.at(Btc.TxOut, outs2, i))), c, 3n, t, v, ins, outs2, prevs, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
      %Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, outs2, i), Some{o}, e2) :
        {Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(Some{o})), c, 3n, t, v, ins, outs, prevs, lt, i) == Sig.bip341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(_)), c, 3n, t, v, ins, outs2, prevs, lt, i) : Maybe<&2, List<&2, Sig.Piece>>}
      go_outs(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, prevs, i), Sig.annex(ax), Sig.one(Sig.single(Some{o})), c, 3n, t, v, ins, outs, outs2, prevs, lt, i, {==})
    case 0n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 0n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 0n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(0n, 3n, eb, {==}))
    case 1n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 1n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 1n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(1n, 3n, eb, {==}))
    case 2n _:
      Empty.absurd({Sig.bip341.ok(ok, c, 2n, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 2n, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(2n, 3n, eb, {==}))
    case 4n+k _:
      Empty.absurd({Sig.bip341.ok(ok, c, 4n+k, t, v, ins, outs, prevs, lt, i, ax) == Sig.bip341.ok(ok, c, 4n+k, t, v, ins, outs2, prevs, lt, i, ax) : Maybe<&2, List<&2, Sig.Piece>>}, ne_lit(4n+k, 3n, eb, {==}))

def Laws.single_341(v, ins, pre, pre2, o, post, post2, lt, i, prevs, t, ax, e1, e2, h):
  single341.a(Nat.mod(t, 4n), Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, prevs)))), Sig.acp(t), t, v, ins, List.append(&2, Btc.TxOut, pre, Con{o, post}),
    List.append(&2, Btc.TxOut, pre2, Con{o, post2}), o, prevs, lt, i, ax, h, at_mid_i(Btc.TxOut, pre, o, post, i, e1), at_mid_i(Btc.TxOut, pre2, o, post2, i, e2))

def nonempty(-A: Data, xs: List<&2, A>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+x, +t}:
      True{}

def tail_of(-A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +t}:
      t

def drop_n(-A: Data, n: Nat, xs: List<&2, A>) -> List<&2, A>:
  match n:
    case 0n:
      xs
    case 1n+k:
      drop_n(A, k, tail_of(A, xs))

def app_cancel(-A: Data, +xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>,
  +e: {List.append(&2, A, xs, ys) == List.append(&2, A, xs, zs) : List<&2, A>}) -> {ys == zs : List<&2, A>}:
  match xs:
    case Nil{}:
      e
    case Con{+x, +t}:
      app_cancel(A, t, ys, zs, Equal.cong(List<&2, A>, List<&2, A>, l => tail_of(A, l), Con{x, List.append(&2, A, t, ys)}, Con{x, List.append(&2, A, t, zs)}, e))

def oct_of(p: Sig.Piece) -> List<&2, Nat>:
  match p:
    case Sig.Raw{+xs}:
      xs
    case Sig.Hashed{+xs}:
      xs
    case Sig.Hashed2{+xs}:
      xs

# The octets of piece n of a message, or nothing.
def oct_at(ps: List<&2, Sig.Piece>, n: Nat) -> List<&2, Nat>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, +t}:
      match n:
        case 0n:
          oct_of(p)
        case 1n+k:
          oct_at(t, k)

def msg_of(mm: Maybe<&2, List<&2, Sig.Piece>>) -> List<&2, Sig.Piece>:
  match mm:
    case None{}:
      Nil{}
    case Some{+ps}:
      ps

def same_msg(+x: Maybe<&2, List<&2, Sig.Piece>>, +y: Maybe<&2, List<&2, Sig.Piece>>, +m: List<&2, Sig.Piece>, +h1: {x == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {y == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) -> {x == y : Maybe<&2, List<&2, Sig.Piece>>}:
  Equal.trans(Maybe<&2, List<&2, Sig.Piece>>, x, Some{m}, y, h1, Equal.sym(Maybe<&2, List<&2, Sig.Piece>>, y, Some{m}, h2))

def vb_rest_inj(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +hx: Laws.W32(Btc.len(xs)), +hy: Laws.W32(Btc.len(ys)),
  +e: {Btc.cat(Btc.varbytes(xs), r1) == Btc.cat(Btc.varbytes(ys), r2) : List<&2, Nat>}) -> Laws.Both({xs == ys : List<&2, Nat>}, {r1 == r2 : List<&2, Nat>}):
  +g = Equal.trans(Maybe<&2, Btc.Got<List<&2, Nat>>>, G(List<&2, Nat>, xs, r1), Btc.rvarbytes(Btc.cat(Btc.varbytes(ys), r2)), G(List<&2, Nat>, ys, r2),
    Equal.trans(Maybe<&2, Btc.Got<List<&2, Nat>>>, G(List<&2, Nat>, xs, r1), Btc.rvarbytes(Btc.cat(Btc.varbytes(xs), r1)), Btc.rvarbytes(Btc.cat(Btc.varbytes(ys), r2)),
      Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rvarbytes(Btc.cat(Btc.varbytes(xs), r1)), G(List<&2, Nat>, xs, r1), rt_varbytes(xs, r1, hx)),
      Equal.cong(List<&2, Nat>, Maybe<&2, Btc.Got<List<&2, Nat>>>, z => Btc.rvarbytes(z), Btc.cat(Btc.varbytes(xs), r1), Btc.cat(Btc.varbytes(ys), r2), e)),
    rt_varbytes(ys, r2, hy))
  (got_val(List<&2, Nat>, Nil{}, xs, r1, ys, r2, g), got_rest(List<&2, Nat>, Nil{}, xs, r1, ys, r2, g))

def le_rest_inj(+x: Nat, +y: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +hx: Laws.W32(x), +hy: Laws.W32(y),
  +e: {Btc.cat(Btc.le(4n, x), r1) == Btc.cat(Btc.le(4n, y), r2) : List<&2, Nat>}) -> Laws.Both({x == y : Nat}, {r1 == r2 : List<&2, Nat>}):
  +g = Equal.trans(Maybe<&2, Btc.Got<Nat>>, G(Nat, x, r1), Btc.rle(4n, Btc.cat(Btc.le(4n, y), r2)), G(Nat, y, r2),
    Equal.trans(Maybe<&2, Btc.Got<Nat>>, G(Nat, x, r1), Btc.rle(4n, Btc.cat(Btc.le(4n, x), r1)), Btc.rle(4n, Btc.cat(Btc.le(4n, y), r2)),
      Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.cat(Btc.le(4n, x), r1)), G(Nat, x, r1), rt_le(4n, x, r1, fits_lt(4n, x, hx))),
      Equal.cong(List<&2, Nat>, Maybe<&2, Btc.Got<Nat>>, z => Btc.rle(4n, z), Btc.cat(Btc.le(4n, x), r1), Btc.cat(Btc.le(4n, y), r2), e)),
    rt_le(4n, y, r2, fits_lt(4n, y, hy)))
  (got_val(Nat, 0n, x, r1, y, r2, g), got_rest(Nat, 0n, x, r1, y, r2, g))

def sats_eq(+hi: Nat, +lo: Nat, +hi2: Nat, +lo2: Nat, +eh: {hi == hi2 : Nat}, +el: {lo == lo2 : Nat}) -> {Btc.Sats{hi, lo} == Btc.Sats{hi2, lo2} : Btc.Sats}:
  %el : {Btc.Sats{hi, lo} == Btc.Sats{hi2, _} : Btc.Sats}
  %eh : {Btc.Sats{hi, lo} == Btc.Sats{_, lo} : Btc.Sats}
  {==}

def amt.b(+hi: Nat, +lo: Nat, +hi2: Nat, +lo2: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +bh: Laws.W32(hi), +bh2: Laws.W32(hi2), +el: {lo == lo2 : Nat},
  +c: Laws.Both({hi == hi2 : Nat}, {r1 == r2 : List<&2, Nat>})) -> Laws.Both({Btc.Sats{hi, lo} == Btc.Sats{hi2, lo2} : Btc.Sats}, {r1 == r2 : List<&2, Nat>}):
  (+eh, +er) = c
  (sats_eq(hi, lo, hi2, lo2, eh, el), er)

def amt.a(+hi: Nat, +lo: Nat, +hi2: Nat, +lo2: Nat, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +bh: Laws.W32(hi), +bh2: Laws.W32(hi2),
  +c: Laws.Both({lo == lo2 : Nat}, {Btc.cat(Btc.le(4n, hi), r1) == Btc.cat(Btc.le(4n, hi2), r2) : List<&2, Nat>})) ->
  Laws.Both({Btc.Sats{hi, lo} == Btc.Sats{hi2, lo2} : Btc.Sats}, {r1 == r2 : List<&2, Nat>}):
  (+el, +eR) = c
  amt.b(hi, lo, hi2, lo2, r1, r2, bh, bh2, el, le_rest_inj(hi, hi2, r1, r2, bh, bh2, eR))

# An amount and what follows it read back uniquely.
def amt_rest_inj(+a: Btc.Sats, +a2: Btc.Sats, +r1: List<&2, Nat>, +r2: List<&2, Nat>, +ha: Laws.Amt(a), +ha2: Laws.Amt(a2),
  +e: {Btc.cat(Sig.amount(a), r1) == Btc.cat(Sig.amount(a2), r2) : List<&2, Nat>}) -> Laws.Both({a == a2 : Btc.Sats}, {r1 == r2 : List<&2, Nat>}):
  match a a2:
    case Btc.Sats{+hi, +lo} Btc.Sats{+hi2, +lo2}:
      (+bh, +bl) = ha
      (+bh2, +bl2) = ha2
      +e2 = Equal.trans(List<&2, Nat>, Btc.cat(Btc.le(4n, lo), Btc.cat(Btc.le(4n, hi), r1)), Btc.cat(Btc.cat(Btc.le(4n, lo2), Btc.le(4n, hi2)), r2), Btc.cat(Btc.le(4n, lo2), Btc.cat(Btc.le(4n, hi2), r2)),
        Equal.trans(List<&2, Nat>, Btc.cat(Btc.le(4n, lo), Btc.cat(Btc.le(4n, hi), r1)), Btc.cat(Btc.cat(Btc.le(4n, lo), Btc.le(4n, hi)), r1), Btc.cat(Btc.cat(Btc.le(4n, lo2), Btc.le(4n, hi2)), r2),
          ssoc(Btc.le(4n, lo), Btc.le(4n, hi), r1), e),
        Equal.sym(List<&2, Nat>, Btc.cat(Btc.le(4n, lo2), Btc.cat(Btc.le(4n, hi2), r2)), Btc.cat(Btc.cat(Btc.le(4n, lo2), Btc.le(4n, hi2)), r2), ssoc(Btc.le(4n, lo2), Btc.le(4n, hi2), r2)))
      amt.a(hi, lo, hi2, lo2, r1, r2, bh, bh2, le_rest_inj(lo, lo2, Btc.cat(Btc.le(4n, hi), r1), Btc.cat(Btc.le(4n, hi2), r2), bl, bl2, e2))

def nil_r(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +e: {xs == ys : List<&2, Nat>}) -> {Btc.cat(xs, Nil{}) == Btc.cat(ys, Nil{}) : List<&2, Nat>}:
  Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, Nil{}), xs, ys, e)

def c143.both(+sc: List<&2, Nat>, +sc2: List<&2, Nat>, +a: Btc.Sats, +a2: Btc.Sats, +p: Laws.Both({sc == sc2 : List<&2, Nat>}, {Nil{} == Nil{} : List<&2, Nat>}),
  +q: Laws.Both({a == a2 : Btc.Sats}, {Nil{} == Nil{} : List<&2, Nat>})) -> Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  (+es, +rs) = p
  (+ea, +ra) = q
  (es, ea)

def c143.fin(+a: Btc.Sats, +a2: Btc.Sats, +sc: List<&2, Nat>, +sc2: List<&2, Nat>,
  +ok: Laws.Both(Laws.W32(Btc.len(sc)), Laws.Both(Laws.W32(Btc.len(sc2)), Laws.Both(Laws.Amt(a), Laws.Amt(a2)))),
  +ev: {Btc.varbytes(sc) == Btc.varbytes(sc2) : List<&2, Nat>}, +ea: {Sig.amount(a) == Sig.amount(a2) : List<&2, Nat>}) -> Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  (+h1, +r1) = ok
  (+h2, +r2) = r1
  (+ha, +ha2) = r2
  c143.both(sc, sc2, a, a2, vb_rest_inj(sc, sc2, Nil{}, Nil{}, h1, h2, nil_r(Btc.varbytes(sc), Btc.varbytes(sc2), ev)),
    amt_rest_inj(a, a2, Nil{}, Nil{}, ha, ha2, nil_r(Sig.amount(a), Sig.amount(a2), ea)))

def c143.go(+mi: Maybe<&2, Btc.TxIn>, +o: Maybe<&2, Sig.Piece>, +c: Bool, +b: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +lt: Nat, +sc: List<&2, Nat>, +sc2: List<&2, Nat>, +a: Btc.Sats, +a2: Btc.Sats, +t: Nat, +m: List<&2, Sig.Piece>,
  +ok: Laws.Both(Laws.W32(Btc.len(sc)), Laws.Both(Laws.W32(Btc.len(sc2)), Laws.Both(Laws.Amt(a), Laws.Amt(a2)))),
  +h1: {Sig.bip143.go(mi, o, c, b, v, ins, lt, sc, a, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip143.go(mi, o, c, b, v, ins, lt, sc2, a2, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  match mi o:
    case None{} _:
      Empty.absurd(Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}), none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} None{}:
      Empty.absurd(Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}), none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{+op}:
      +eq = same_msg(Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc, a, t), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc2, a2, t), m, h1, h2)
      c143.fin(a, a2, sc, sc2, ok,
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 4n), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc, a, t), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc2, a2, t), eq),
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 5n), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc, a, t), Sig.bip143.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{op}, c, b, v, ins, lt, sc2, a2, t), eq))

def c143.top(+tx: Btc.Tx, +i: Nat, +sc: List<&2, Nat>, +sc2: List<&2, Nat>, +a: Btc.Sats, +a2: Btc.Sats, +t: Nat, +m: List<&2, Sig.Piece>,
  +ok: Laws.Both(Laws.W32(Btc.len(sc)), Laws.Both(Laws.W32(Btc.len(sc2)), Laws.Both(Laws.Amt(a), Laws.Amt(a2)))),
  +h1: {Sig.bip143(tx, i, sc, a, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip143(tx, i, sc2, a2, t) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  Laws.Both({sc == sc2 : List<&2, Nat>}, {a == a2 : Btc.Sats}):
  match tx:
    case Btc.Tx{+v, +ins, +outs, +lt}:
      c143.go(Sig.at(Btc.TxIn, ins, i), Sig.outs143(Sig.base143(t), outs, i), Sig.acp(t), Sig.base143(t), v, ins, lt, sc, sc2, a, a2, t, m, ok, h1, h2)

def Laws.commits_143(tx, i, sc, sc2, a, a2, t, m, ok, h1, h2):
  c143.top(tx, i, sc, sc2, a, a2, t, m, ok, h1, h2)

def both_l(-A: Data, -B: Data, +p: Laws.Both(A, B)) -> A:
  (+x, +y) = p
  x

def both_r(-A: Data, -B: Data, +p: Laws.Both(A, B)) -> B:
  (+x, +y) = p
  y

def out_at(+ys: List<&2, Btc.TxOut>, +i: Nat, +o: Btc.TxOut, +h: Laws.Outs(ys), +e: {Sig.at(Btc.TxOut, ys, i) == Some{o} : Maybe<&2, Btc.TxOut>}) -> Laws.Out(o):
  match ys i:
    case Nil{} _:
      Empty.absurd(Laws.Out(o), none_some(Btc.TxOut, o, e))
    case Con{+y, +t} 0n:
      (+hy, +ht) = h
      %some_inj(Btc.TxOut, y, y, o, e) : Laws.Out(_)
      hy
    case Con{+y, +t} 1n+j:
      (+hy, +ht) = h
      out_at(t, j, o, ht, e)

# Outputs whose amounts and scripts serialize the same are the same outputs.
def outs_inj(+p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +h1: Laws.Outs(p1), +h2: Laws.Outs(p2), +ea: {Sig.amounts(p1) == Sig.amounts(p2) : List<&2, Nat>},
  +es: {Sig.scripts(p1) == Sig.scripts(p2) : List<&2, Nat>}) -> {p1 == p2 : List<&2, Btc.TxOut>}:
  match p1 p2:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{Btc.TxOut{Btc.Sats{+hi, +lo}, +s}, +t}:
      Empty.absurd({Nil{} == Con{Btc.TxOut{Btc.Sats{hi, lo}, s}, t} : List<&2, Btc.TxOut>},
        no(Equal.cong(List<&2, Nat>, Bool, z => nonempty(Nat, z), Nil{}, Btc.cat(Sig.amount(Btc.Sats{hi, lo}), Sig.amounts(t)), ea)))
    case Con{Btc.TxOut{Btc.Sats{+hi, +lo}, +s}, +t} Nil{}:
      Empty.absurd({Con{Btc.TxOut{Btc.Sats{hi, lo}, s}, t} == Nil{} : List<&2, Btc.TxOut>},
        no2(Equal.cong(List<&2, Nat>, Bool, z => nonempty(Nat, z), Btc.cat(Sig.amount(Btc.Sats{hi, lo}), Sig.amounts(t)), Nil{}, ea)))
    case Con{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +s1}, +t1} Con{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +s2}, +t2}:
      (+o1, +r1) = h1
      (+bh1, +x1) = o1
      (+bl1, +sz1) = x1
      (+oc1, +hs1) = sz1
      (+o2, +r2) = h2
      (+bh2, +x2) = o2
      (+bl2, +sz2) = x2
      (+oc2, +hs2) = sz2
      +ar = amt_rest_inj(Btc.Sats{hi1, lo1}, Btc.Sats{hi2, lo2}, Sig.amounts(t1), Sig.amounts(t2), (bh1, bl1), (bh2, bl2), ea)
      +vr = vb_rest_inj(s1, s2, Sig.scripts(t1), Sig.scripts(t2), hs1, hs2, es)
      +ih = outs_inj(t1, t2, r1, r2, both_r({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Sig.amounts(t1) == Sig.amounts(t2) : List<&2, Nat>}, ar),
        both_r({s1 == s2 : List<&2, Nat>}, {Sig.scripts(t1) == Sig.scripts(t2) : List<&2, Nat>}, vr))
      %both_l({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Sig.amounts(t1) == Sig.amounts(t2) : List<&2, Nat>}, ar) :
        {Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, t1} == Con{Btc.TxOut{_, s2}, t2} : List<&2, Btc.TxOut>}
      %both_l({s1 == s2 : List<&2, Nat>}, {Sig.scripts(t1) == Sig.scripts(t2) : List<&2, Nat>}, vr) :
        {Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, t1} == Con{Btc.TxOut{Btc.Sats{hi1, lo1}, _}, t2} : List<&2, Btc.TxOut>}
      %ih : {Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, t1} == Con{Btc.TxOut{Btc.Sats{hi1, lo1}, s1}, _} : List<&2, Btc.TxOut>}
      {==}

def c341.acp(+txid: List<&2, Nat>, +vout: Nat, +q: Nat, +hi1: Nat, +lo1: Nat, +spk1: List<&2, Nat>, +hi2: Nat, +lo2: Nat, +spk2: List<&2, Nat>, +o1: Laws.Out(Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}), +o2: Laws.Out(Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}),
  +ei: {Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)))) == Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)))) : List<&2, Nat>}) -> {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}:
  (+bh1, +x1) = o1
  (+bl1, +sz1) = x1
  (+oc1, +hs1) = sz1
  (+bh2, +x2) = o2
  (+bl2, +sz2) = x2
  (+oc2, +hs2) = sz2
  +eo = app_cancel(Nat, Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q))),
    Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q))), ei)
  +ar = amt_rest_inj(Btc.Sats{hi1, lo1}, Btc.Sats{hi2, lo2}, Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)), (bh1, bl1), (bh2, bl2), eo)
  +vr = vb_rest_inj(spk1, spk2, Btc.le(4n, q), Btc.le(4n, q), hs1, hs2,
    both_r({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)) == Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)) : List<&2, Nat>}, ar))
  %both_l({Btc.Sats{hi1, lo1} == Btc.Sats{hi2, lo2} : Btc.Sats}, {Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q)) == Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q)) : List<&2, Nat>}, ar) :
    {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{_, spk2}} : Maybe<&2, Btc.TxOut>}
  %both_l({spk1 == spk2 : List<&2, Nat>}, {Btc.le(4n, q) == Btc.le(4n, q) : List<&2, Nat>}, vr) : {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi1, lo1}, _}} : Maybe<&2, Btc.TxOut>}
  {==}

def c341.main(c: Bool, +txid: List<&2, Nat>, +vout: Nat, +s: List<&2, Nat>, +q: Nat, +w: List<&2, List<&2, Nat>>, +hi1: Nat, +lo1: Nat, +spk1: List<&2, Nat>, +hi2: Nat, +lo2: Nat, +spk2: List<&2, Nat>,
  +sp: Nat, +xp: List<&2, Sig.Piece>, +bk: List<&2, Sig.Piece>, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)),
  +ep1: {Sig.at(Btc.TxOut, p1, i) == Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} : Maybe<&2, Btc.TxOut>}, +ep2: {Sig.at(Btc.TxOut, p2, i) == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>},
  +h1: {Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, c, b, t, v, ins, outs, p1, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, c, b, t, v, ins, outs, p2, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) -> {Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}:
  match c:
    case True{}:
      (+hp1, +hp2) = ok
      +eq = same_msg(Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p2, lt, i), m, h1, h2)
      +ed = Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Sig.Piece>, mm => drop_n(Sig.Piece, 3n, msg_of(mm)), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, True{}, b, t, v, ins, outs, p2, lt, i), eq)
      +ec = app_cancel(Sig.Piece, Sig.front341(b, outs), Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, ed)
      c341.acp(txid, vout, q, hi1, lo1, spk1, hi2, lo2, spk2, out_at(p1, i, Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}, hp1, ep1), out_at(p2, i, Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}, hp2, ep2),
        Equal.cong(List<&2, Sig.Piece>, List<&2, Nat>, l => oct_at(l, 1n), Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi1, lo1}), Btc.cat(Btc.varbytes(spk1), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, Con{Sig.Raw{[sp]}, Con{Sig.Raw{Btc.cat(Btc.cat(txid, Btc.le(4n, vout)), Btc.cat(Sig.amount(Btc.Sats{hi2, lo2}), Btc.cat(Btc.varbytes(spk2), Btc.le(4n, q))))}, Sig.pcat(xp, bk)}}, ec))
    case False{}:
      (+hp1, +hp2) = ok
      +eq = same_msg(Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p2, lt, i), m, h1, h2)
      +ep = outs_inj(p1, p2, hp1, hp2,
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 4n), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p2, lt, i), eq),
        Equal.cong(Maybe<&2, List<&2, Sig.Piece>>, List<&2, Nat>, mm => oct_at(msg_of(mm), 5n), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p1, lt, i), Sig.bip341.go(Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}}, Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}}, Some{Sig.Ext{sp, xp}}, Some{bk}, False{}, b, t, v, ins, outs, p2, lt, i), eq))
      Equal.trans(Maybe<&2, Btc.TxOut>, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Sig.at(Btc.TxOut, p2, i), Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}},
        Equal.trans(Maybe<&2, Btc.TxOut>, Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, Sig.at(Btc.TxOut, p1, i), Sig.at(Btc.TxOut, p2, i), Equal.sym(Maybe<&2, Btc.TxOut>, Sig.at(Btc.TxOut, p1, i), Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}}, ep1),
          Equal.cong(List<&2, Btc.TxOut>, Maybe<&2, Btc.TxOut>, l => Sig.at(Btc.TxOut, l, i), p1, p2, ep)),
        ep2)

def c341.go(+mi: Maybe<&2, Btc.TxIn>, +q1: Maybe<&2, Btc.TxOut>, +q2: Maybe<&2, Btc.TxOut>, +xx: Maybe<&2, Sig.Ext>, +k: Maybe<&2, List<&2, Sig.Piece>>, +c: Bool, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>,
  +lt: Nat, +i: Nat, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)), +ep1: {Sig.at(Btc.TxOut, p1, i) == q1 : Maybe<&2, Btc.TxOut>}, +ep2: {Sig.at(Btc.TxOut, p2, i) == q2 : Maybe<&2, Btc.TxOut>},
  +h1: {Sig.bip341.go(mi, q1, xx, k, c, b, t, v, ins, outs, p1, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341.go(mi, q2, xx, k, c, b, t, v, ins, outs, p2, lt, i) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  {q1 == q2 : Maybe<&2, Btc.TxOut>}:
  match mi q1 q2 xx k:
    case None{} _ _ _ _:
      Empty.absurd({q1 == q2 : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} None{} _ _ _:
      Empty.absurd({None{} == q2 : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} None{} _ _:
      Empty.absurd({Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == None{} : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h2))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} Some{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +spk2}} None{} _:
      Empty.absurd({Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} Some{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +spk2}} Some{Sig.Ext{+sp, +xp}} None{}:
      Empty.absurd({Some{Btc.TxOut{Btc.Sats{hi1, lo1}, spk1}} == Some{Btc.TxOut{Btc.Sats{hi2, lo2}, spk2}} : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case Some{Btc.TxIn{Btc.OutPoint{txid, vout}, s, q, w}} Some{Btc.TxOut{Btc.Sats{+hi1, +lo1}, +spk1}} Some{Btc.TxOut{Btc.Sats{+hi2, +lo2}, +spk2}} Some{Sig.Ext{+sp, +xp}} Some{+bk}:
      c341.main(c, txid, vout, s, q, w, hi1, lo1, spk1, hi2, lo2, spk2, sp, xp, bk, b, t, v, ins, outs, p1, p2, lt, i, m, ok, ep1, ep2, h1, h2)

def c341.ok(ok1: Bool, ok2: Bool, +c: Bool, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Btc.TxIn>, +outs: List<&2, Btc.TxOut>, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +lt: Nat, +i: Nat,
  +ax: Maybe<&2, List<&2, Nat>>, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)),
  +h1: {Sig.bip341.ok(ok1, c, b, t, v, ins, outs, p1, lt, i, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341.ok(ok2, c, b, t, v, ins, outs, p2, lt, i, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  {Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}:
  match ok1 ok2:
    case False{} _:
      Empty.absurd({Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h1))
    case True{} False{}:
      Empty.absurd({Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}, none_some(List<&2, Sig.Piece>, m, h2))
    case True{} True{}:
      c341.go(Sig.at(Btc.TxIn, ins, i), Sig.at(Btc.TxOut, p1, i), Sig.at(Btc.TxOut, p2, i), Sig.annex(ax), Sig.back341(b, outs, i), c, b, t, v, ins, outs, p1, p2,
        lt, i, m, ok, {==}, {==}, h1, h2)

def c341.top(+tx: Btc.Tx, +i: Nat, +p1: List<&2, Btc.TxOut>, +p2: List<&2, Btc.TxOut>, +t: Nat, +ax: Maybe<&2, List<&2, Nat>>, +m: List<&2, Sig.Piece>, +ok: Laws.Both(Laws.Outs(p1), Laws.Outs(p2)),
  +h1: {Sig.bip341(tx, i, p1, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}, +h2: {Sig.bip341(tx, i, p2, t, ax) == Some{m} : Maybe<&2, List<&2, Sig.Piece>>}) ->
  {Sig.at(Btc.TxOut, p1, i) == Sig.at(Btc.TxOut, p2, i) : Maybe<&2, Btc.TxOut>}:
  match tx:
    case Btc.Tx{+v, +ins, +outs, +lt}:
      c341.ok(Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, p1)))), Bool.and(Sig.valid341(t), Bool.or(Sig.acp(t), Nat.is_eq(Btc.count(Btc.TxIn, ins), Btc.count(Btc.TxOut, p2)))), Sig.acp(t), Nat.mod(t, 4n), t, v, ins, outs, p1, p2,
        lt, i, ax, m, ok, h1, h2)

def Laws.commits_341(tx, i, prevs, prevs2, t, ax, m, ok, h1, h2):
  c341.top(tx, i, prevs, prevs2, t, ax, m, ok, h1, h2)

def len_app_l(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> MNat.le(Btc.len(xs), Btc.len(Btc.cat(xs, ys))):
  %MList.length_append_sym(&2, Nat, xs, ys) : MNat.le(Btc.len(xs), _)
  MNat.le_add_right(Btc.len(xs), Btc.len(ys))

def len_app_r(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> MNat.le(Btc.len(ys), Btc.len(Btc.cat(xs, ys))):
  %MList.length_append_sym(&2, Nat, xs, ys) : MNat.le(Btc.len(ys), _)
  MNat.le_add_left(Btc.len(ys), Btc.len(xs))

def one_le_entry(+x: Nat, +ks: List<&2, Nat>, +v: List<&2, Nat>) -> MNat.le(1n, Btc.len(Psbt.entry(Psbt.Entry{Con{x, ks}, v}))):
  +vk = Btc.varbytes(Con{x, ks})
  MNat.le_trans(1n, Btc.len(vk), Btc.len(Btc.cat(vk, Btc.varbytes(v))),
    MNat.le_trans(1n, Btc.len(Con{x, ks}), Btc.len(vk), MNat.succ_le_succ(0n, Btc.len(ks), MNat.zero_le(Btc.len(ks))),
      len_app_r(Btc.varint(Btc.len(Con{x, ks})), Con{x, ks})),
    len_app_l(vk, Btc.varbytes(v)))

# A map has fewer entries than octets.
def map_len(+m: List<&2, Psbt.Entry>, +ok: Laws.MapOK(m)) -> MNat.le(1n+Btc.count(Psbt.Entry, m), Btc.len(Psbt.map(m))):
  match m:
    case Nil{}:
      {==}
    case Con{Psbt.Entry{Nil{}, +v}, +t}:
      (+he, +ht) = ok
      (+hk, +hr) = he
      Empty.absurd(MNat.le(1n+Btc.count(Psbt.Entry, Con{Psbt.Entry{Nil{}, v}, t}), Btc.len(Psbt.map(Con{Psbt.Entry{Nil{}, v}, t}))), hk)
    case Con{Psbt.Entry{Con{+x, +ks}, +v}, +t}:
      (+he, +ht) = ok
      %MList.length_append_sym(&2, Nat, Psbt.entry(Psbt.Entry{Con{x, ks}, v}), Psbt.map(t)) : MNat.le(1n+(1n+Btc.count(Psbt.Entry, t)), _)
      MNat.add_le_add(1n, 1n+Btc.count(Psbt.Entry, t), Btc.len(Psbt.entry(Psbt.Entry{Con{x, ks}, v})), Btc.len(Psbt.map(t)), one_le_entry(x, ks, v), map_len(t, ht))

def map_lt(+m: List<&2, Psbt.Entry>, +rest: List<&2, Nat>, +ok: Laws.MapOK(m)) -> MNat.lt(Btc.count(Psbt.Entry, m), Btc.len(Btc.cat(Psbt.map(m), rest))):
  %MNat.is_lt_eq_succ_le_sym(Btc.count(Psbt.Entry, m), Btc.len(Btc.cat(Psbt.map(m), rest))) : {_ == True{} : Bool}
  MNat.le_trans(1n+Btc.count(Psbt.Entry, m), Btc.len(Psbt.map(m)), Btc.len(Btc.cat(Psbt.map(m), rest)), map_len(m, ok), len_app_l(Psbt.map(m), rest))

def rt_map(+m: List<&2, Psbt.Entry>, +rest: List<&2, Nat>, +f: Nat, +ok: Laws.MapOK(m), +hf: MNat.lt(Btc.count(Psbt.Entry, m), f)) ->
  {Psbt.rmap(f, Btc.cat(Psbt.map(m), rest)) == G(List<&2, Psbt.Entry>, m, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}:
  match m f:
    case Nil{} 0n:
      Empty.absurd({Psbt.rmap(0n, Btc.cat(Psbt.map(Nil{}), rest)) == G(List<&2, Psbt.Entry>, Nil{}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, MNat.lt_irrefl(0n, hf))
    case Nil{} 1n+g:
      {==}
    case Con{Psbt.Entry{Nil{}, +v}, +t} _:
      (+he, +ht) = ok
      (+hk, +hr) = he
      Empty.absurd({Psbt.rmap(f, Btc.cat(Psbt.map(Con{Psbt.Entry{Nil{}, v}, t}), rest)) == G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Nil{}, v}, t}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, hk)
    case Con{Psbt.Entry{Con{+x, +ks}, +v}, +t} 0n:
      Empty.absurd({Psbt.rmap(0n, Btc.cat(Psbt.map(Con{Psbt.Entry{Con{x, ks}, v}, t}), rest)) == G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, MNat.lt_zero(1n+Btc.count(Psbt.Entry, t), hf))
    case Con{Psbt.Entry{Con{+x, +ks}, +v}, +t} 1n+g:
      (+he, +ht) = ok
      (+hk, +hr) = he
      (+hkl, +hvl) = hr
      +vk = Btc.varbytes(Con{x, ks})
      +vv = Btc.varbytes(v)
      +mt = Psbt.map(t)
      +R2 = Btc.cat(mt, rest)
      +R1 = Btc.cat(vv, R2)
      %Equal.trans(List<&2, Nat>, Btc.cat(vk, R1), Btc.cat(Btc.cat(vk, vv), R2), Btc.cat(Btc.cat(Btc.cat(vk, vv), mt), rest), ssoc(vk, vv, R2), ssoc(Btc.cat(vk, vv), mt, rest)) :
        {Psbt.rmap(1n+g, _) == G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}
      bind(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(Btc.cat(vk, R1)), Con{x, ks}, R1, +k => +r => Psbt.key.case(k, Some{Btc.Got{Nil{}, r}}, +x2 => +t2 => Btc.then(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x2, t2}, v2}, es}, r3)))), G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest), rt_varbytes(Con{x, ks}, R1, hkl),
        bind(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(Btc.cat(vv, R2)), v, R2, +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v2}, es}, r3)), G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest), rt_varbytes(v, R2, hvl),
          bind(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, R2), t, rest, +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3), G(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, t}, rest), rt_map(t, rest, g, ht, MNat.lt_of_succ_lt_succ(Btc.count(Psbt.Entry, t), g, hf)), {==})))

def rt_maps(+ms: List<&2, List<&2, Psbt.Entry>>, +rest: List<&2, Nat>, +ok: Laws.MapsOK(ms)) -> {Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, ms), Btc.cat(Psbt.maps(ms), rest)) == G(List<&2, List<&2, Psbt.Entry>>, ms, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}:
  match ms:
    case Nil{}:
      {==}
    case Con{+m, +t}:
      (+hm, +ht) = ok
      +R = Btc.cat(Psbt.maps(t), rest)
      +B = Btc.cat(Psbt.map(m), R)
      %ssoc(Psbt.map(m), Psbt.maps(t), rest) : {Psbt.rmaps(1n+Btc.count(List<&2, Psbt.Entry>, t), _) == G(List<&2, List<&2, Psbt.Entry>>, Con{m, t}, rest) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}
      bind(List<&2, Psbt.Entry>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmap(Btc.len(B), B), m, R,
        +m2 => +r => Btc.then(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, t), r), +ms2 => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m2, ms2}, r2)), G(List<&2, List<&2, Psbt.Entry>>, Con{m, t}, rest),
        rt_map(m, R, Btc.len(B), hm, map_lt(m, R, hm)),
        bind(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, t), R), t, rest, +ms2 => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms2}, r2), G(List<&2, List<&2, Psbt.Entry>>, Con{m, t}, rest),
          rt_maps(t, rest, ht), {==}))

def rt_psbt(+p: Psbt.Psbt, +ok: Laws.PsbtOK(p)) -> {Psbt.parse(Psbt.serialize(p)) == Some{p} : Maybe<&2, Psbt.Psbt>}:
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      (+hg, +r1) = ok
      (+hi, +r2) = r1
      (+ho, +r3) = r2
      (+hs, +hv) = r3
      +P : Psbt.Psbt = Psbt.Psbt{g, ins, outs}
      +mo = Psbt.maps(outs)
      +R2 = Btc.cat(Psbt.maps(ins), mo)
      +R = Btc.cat(Psbt.map(g), R2)
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>, Psbt.rmap(Btc.len(R), R), G(List<&2, Psbt.Entry>, g, R2), rt_map(g, R2, Btc.len(R), hg, map_lt(g, R2, hg))) : {Psbt.keep(Psbt.body(_)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Maybe<&2, Psbt.Shape>, Psbt.shape(g), Some{Psbt.Shape{Btc.count(List<&2, Psbt.Entry>, ins), Btc.count(List<&2, Psbt.Entry>, outs)}}, hs) :
        {Psbt.keep(Psbt.body.shape(_, g, R2)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, ins), R2), G(List<&2, List<&2, Psbt.Entry>>, ins, mo), rt_maps(ins, mo, hi)) :
        {Psbt.keep(Psbt.final.ins(g, Btc.count(List<&2, Psbt.Entry>, outs), _)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %MList.append_nil(&2, Nat, mo) : {Psbt.keep(Psbt.final.outs(g, ins, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, outs), _))) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, Psbt.rmaps(Btc.count(List<&2, Psbt.Entry>, outs), Btc.cat(mo, Nil{})), G(List<&2, List<&2, Psbt.Entry>>, outs, Nil{}), rt_maps(outs, Nil{}, ho)) :
        {Psbt.keep(Psbt.final.outs(g, ins, _)) == Some{P} : Maybe<&2, Psbt.Psbt>}
      %Equal.sym(Bool, Psbt.valid(P), True{}, hv) : {Bool.pick(Maybe<&2, Psbt.Psbt>, _, Some{P}, None{}) == Some{P} : Maybe<&2, Psbt.Psbt>}
      {==}

def Laws.psbt_roundtrip(p, ok):
  rt_psbt(p, ok)

def cn_map.e(+bs: List<&2, Nat>, +x: Nat, +ks: List<&2, Nat>, +r1: List<&2, Nat>, +v: List<&2, Nat>, +r2: List<&2, Nat>, +es: List<&2, Psbt.Entry>, +r3: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varbytes(Con{x, ks}), r1) : List<&2, Nat>}, +e2: {r1 == Btc.cat(Btc.varbytes(v), r2) : List<&2, Nat>}, +c3: Laws.Both({r2 == Btc.cat(Psbt.map(es), r3) : List<&2, Nat>}, Laws.Octets(r3)),
  +e: {Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3) == G(List<&2, Psbt.Entry>, m, r) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}) -> Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e3, +o3) = c3
  +E : List<&2, Psbt.Entry> = Con{Psbt.Entry{Con{x, ks}, v}, es}
  %got_val(List<&2, Psbt.Entry>, Nil{}, E, r3, m, r, e) : Laws.Both({bs == Btc.cat(Psbt.map(_), r) : List<&2, Nat>}, Laws.Octets(r))
  %got_rest(List<&2, Psbt.Entry>, Nil{}, E, r3, m, r, e) : Laws.Both({bs == Btc.cat(Psbt.map(E), _) : List<&2, Nat>}, Laws.Octets(_))
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Btc.varbytes(Con{x, ks}), r1), e1) : Laws.Both({_ == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Btc.varbytes(v), r2), e2) : Laws.Both({Btc.cat(Btc.varbytes(Con{x, ks}), _) == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, r2, Btc.cat(Psbt.map(es), r3), e3) : Laws.Both({Btc.cat(Btc.varbytes(Con{x, ks}), Btc.cat(Btc.varbytes(v), _)) == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  %Equal.sym(List<&2, Nat>, Btc.cat(Btc.varbytes(Con{x, ks}), Btc.cat(Btc.varbytes(v), Btc.cat(Psbt.map(es), r3))), Btc.cat(Btc.cat(Btc.varbytes(Con{x, ks}), Btc.varbytes(v)), Btc.cat(Psbt.map(es), r3)),
    ssoc(Btc.varbytes(Con{x, ks}), Btc.varbytes(v), Btc.cat(Psbt.map(es), r3))) :
    Laws.Both({_ == Btc.cat(Psbt.map(E), r3) : List<&2, Nat>}, Laws.Octets(r3))
  (ssoc(Btc.cat(Btc.varbytes(Con{x, ks}), Btc.varbytes(v)), Psbt.map(es), r3), o3)

def cn_map.v(+g: Nat, +bs: List<&2, Nat>, +x: Nat, +ks: List<&2, Nat>, +r1: List<&2, Nat>, +v: List<&2, Nat>, +r2: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r: List<&2, Nat>,
  +e1: {bs == Btc.cat(Btc.varbytes(Con{x, ks}), r1) : List<&2, Nat>}, +cv: CVB(r1, v, r2),
  +e: {Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3)) == G(List<&2, Psbt.Entry>, m, r) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, ih: @c:List<&2, Nat> -> @es:List<&2, Psbt.Entry> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Psbt.rmap(g, c) == G(List<&2, Psbt.Entry>, es, s) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>} -> Laws.Both({c == Btc.cat(Psbt.map(es), s) : List<&2, Nat>}, Laws.Octets(s))) -> Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e2, +o2) = cv
  unbind(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)), Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v}, es}, r3), Btc.Got{m, r}, e,
    +es => +r3 => +ea => +eb => cn_map.e(bs, x, ks, r1, v, r2, es, r3, m, r, e1, e2, ih(r2, es, r3, o2, ea), eb))

def cn_map.k(+g: Nat, +bs: List<&2, Nat>, +k: List<&2, Nat>, +r: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +rr: List<&2, Nat>, +cv: CVB(bs, k, r),
  +e: {Psbt.key.case(k, Some{Btc.Got{Nil{}, r}}, +x2 => +t2 => Btc.then(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x2, t2}, v2}, es}, r3)))) == G(List<&2, Psbt.Entry>, m, rr) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, ih: @c:List<&2, Nat> -> @es:List<&2, Psbt.Entry> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Psbt.rmap(g, c) == G(List<&2, Psbt.Entry>, es, s) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>} -> Laws.Both({c == Btc.cat(Psbt.map(es), s) : List<&2, Nat>}, Laws.Octets(s))) -> Laws.Both({bs == Btc.cat(Psbt.map(m), rr) : List<&2, Nat>}, Laws.Octets(rr)):
  match k:
    case Nil{}:
      %got_val(List<&2, Psbt.Entry>, Nil{}, Nil{}, r, m, rr, e) : Laws.Both({bs == Btc.cat(Psbt.map(_), rr) : List<&2, Nat>}, Laws.Octets(rr))
      %got_rest(List<&2, Psbt.Entry>, Nil{}, Nil{}, r, m, rr, e) : Laws.Both({bs == Btc.cat(Psbt.map(Nil{}), _) : List<&2, Nat>}, Laws.Octets(_))
      cv
    case Con{+x, +ks}:
      (+e1, +o1) = cv
      unbind(List<&2, Nat>, List<&2, Psbt.Entry>, Laws.Both({bs == Btc.cat(Psbt.map(m), rr) : List<&2, Nat>}, Laws.Octets(rr)), Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x, ks}, v2}, es}, r3)), Btc.Got{m, rr}, e,
        +v => +r2 => +ea => +eb => cn_map.v(g, bs, x, ks, r, v, r2, m, rr, e1, cn_varbytes(r, v, r2, o1, ea), eb, ih))

# A map that parses is the map's own octets, then the rest.
def cn_map(+f: Nat, +bs: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Psbt.rmap(f, bs) == G(List<&2, Psbt.Entry>, m, r) : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}) -> Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)):
  match f:
    case 0n:
      Empty.absurd(Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)), none_some(Btc.Got<List<&2, Psbt.Entry>>, Btc.Got{m, r}, e))
    case 1n+g:
      unbind(List<&2, Nat>, List<&2, Psbt.Entry>, Laws.Both({bs == Btc.cat(Psbt.map(m), r) : List<&2, Nat>}, Laws.Octets(r)), Btc.rvarbytes(bs), +k => +r => Psbt.key.case(k, Some{Btc.Got{Nil{}, r}}, +x2 => +t2 => Btc.then(List<&2, Nat>, List<&2, Psbt.Entry>, Btc.rvarbytes(r), +v2 => +r2 => Btc.then(List<&2, Psbt.Entry>, List<&2, Psbt.Entry>, Psbt.rmap(g, r2), +es => +r3 => Btc.give(List<&2, Psbt.Entry>, Con{Psbt.Entry{Con{x2, t2}, v2}, es}, r3)))), Btc.Got{m, r}, e,
        +k => +r1 => +ea => +eb => cn_map.k(g, bs, k, r1, m, r, cn_varbytes(bs, k, r1, o, ea), eb,
          +c => +es => +s => +oc => +ec => cn_map(g, c, es, s, oc, ec)))

def cn_maps.e(+bs: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r1: List<&2, Nat>, +ms: List<&2, List<&2, Psbt.Entry>>, +r2: List<&2, Nat>, +xs: List<&2, List<&2, Psbt.Entry>>, +r: List<&2, Nat>, +c1: Laws.Both({bs == Btc.cat(Psbt.map(m), r1) : List<&2, Nat>}, Laws.Octets(r1)), +c2: Laws.Both({r1 == Btc.cat(Psbt.maps(ms), r2) : List<&2, Nat>}, Laws.Octets(r2)),
  +e: {Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2) == G(List<&2, List<&2, Psbt.Entry>>, xs, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}) -> Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e1, +o1) = c1
  (+e2, +o2) = c2
  %got_val(List<&2, List<&2, Psbt.Entry>>, Nil{}, Con{m, ms}, r2, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(_), r) : List<&2, Nat>}, Laws.Octets(r))
  %got_rest(List<&2, List<&2, Psbt.Entry>>, Nil{}, Con{m, ms}, r2, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(Con{m, ms}), _) : List<&2, Nat>}, Laws.Octets(_))
  %Equal.sym(List<&2, Nat>, bs, Btc.cat(Psbt.map(m), r1), e1) : Laws.Both({_ == Btc.cat(Psbt.maps(Con{m, ms}), r2) : List<&2, Nat>}, Laws.Octets(r2))
  %Equal.sym(List<&2, Nat>, r1, Btc.cat(Psbt.maps(ms), r2), e2) : Laws.Both({Btc.cat(Psbt.map(m), _) == Btc.cat(Psbt.maps(Con{m, ms}), r2) : List<&2, Nat>}, Laws.Octets(r2))
  (ssoc(Psbt.map(m), Psbt.maps(ms), r2), o2)

def cn_maps.b(+j: Nat, +bs: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +r1: List<&2, Nat>, +xs: List<&2, List<&2, Psbt.Entry>>, +r: List<&2, Nat>, +c1: Laws.Both({bs == Btc.cat(Psbt.map(m), r1) : List<&2, Nat>}, Laws.Octets(r1)),
  +e: {Btc.then(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(j, r1), +ms => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2)) == G(List<&2, List<&2, Psbt.Entry>>, xs, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}, ih: @c:List<&2, Nat> -> @ys:List<&2, List<&2, Psbt.Entry>> -> @s:List<&2, Nat> -> Laws.Octets(c) -> {Psbt.rmaps(j, c) == G(List<&2, List<&2, Psbt.Entry>>, ys, s) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>} -> Laws.Both({c == Btc.cat(Psbt.maps(ys), s) : List<&2, Nat>}, Laws.Octets(s))) -> Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)):
  (+e1, +o1) = c1
  unbind(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)), Psbt.rmaps(j, r1), +ms => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2), Btc.Got{xs, r}, e,
    +ms => +r2 => +ea => +eb => cn_maps.e(bs, m, r1, ms, r2, xs, r, (e1, o1), ih(r1, ms, r2, o1, ea), eb))

def cn_maps(+n: Nat, +bs: List<&2, Nat>, +xs: List<&2, List<&2, Psbt.Entry>>, +r: List<&2, Nat>, +o: Laws.Octets(bs), +e: {Psbt.rmaps(n, bs) == G(List<&2, List<&2, Psbt.Entry>>, xs, r) : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}) -> Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)):
  match n:
    case 0n:
      %got_val(List<&2, List<&2, Psbt.Entry>>, Nil{}, Nil{}, bs, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(_), r) : List<&2, Nat>}, Laws.Octets(r))
      %got_rest(List<&2, List<&2, Psbt.Entry>>, Nil{}, Nil{}, bs, xs, r, e) : Laws.Both({bs == Btc.cat(Psbt.maps(Nil{}), _) : List<&2, Nat>}, Laws.Octets(_))
      ({==}, o)
    case 1n+j:
      unbind(List<&2, Psbt.Entry>, List<&2, List<&2, Psbt.Entry>>, Laws.Both({bs == Btc.cat(Psbt.maps(xs), r) : List<&2, Nat>}, Laws.Octets(r)), Psbt.rmap(Btc.len(bs), bs),
        +m => +r => Btc.then(List<&2, List<&2, Psbt.Entry>>, List<&2, List<&2, Psbt.Entry>>, Psbt.rmaps(j, r), +ms => +r2 => Btc.give(List<&2, List<&2, Psbt.Entry>>, Con{m, ms}, r2)), Btc.Got{xs, r}, e,
        +m => +r1 => +ea => +eb => cn_maps.b(j, bs, m, r1, xs, r, cn_map(Btc.len(bs), bs, m, r1, o, ea), eb,
          +c => +ys => +s => +oc => +ec => cn_maps(j, c, ys, s, oc, ec)))

def and_true(c: Bool, +d: Bool, +e: {Bool.and(c, d) == True{} : Bool}) -> Laws.Both({c == True{} : Bool}, {d == True{} : Bool}):
  match c:
    case True{}:
      ({==}, e)
    case False{}:
      Empty.absurd(Laws.Both({False{} == True{} : Bool}, {d == True{} : Bool}), no(e))

def same_eq(+a: List<&2, Nat>, +b: List<&2, Nat>, +e: {Psbt.same(a, b) == True{} : Bool}) -> {a == b : List<&2, Nat>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+y, +t}:
      Empty.absurd({Nil{} == Con{y, t} : List<&2, Nat>}, no(e))
    case Con{+x, +s} Nil{}:
      Empty.absurd({Con{x, s} == Nil{} : List<&2, Nat>}, no(e))
    case Con{+x, +s} Con{+y, +t}:
      +ab = and_true(Nat.is_eq(x, y), Psbt.same(s, t), e)
      %MNat.eq_of_is_eq(x, y, both_l({Nat.is_eq(x, y) == True{} : Bool}, {Psbt.same(s, t) == True{} : Bool}, ab)) : {Con{x, s} == Con{_, t} : List<&2, Nat>}
      %same_eq(s, t, both_r({Nat.is_eq(x, y) == True{} : Bool}, {Psbt.same(s, t) == True{} : Bool}, ab)) : {Con{x, s} == Con{x, _} : List<&2, Nat>}
      {==}

def keep.k(c: Bool, +q: Psbt.Psbt, +p: Psbt.Psbt, +e: {Bool.pick(Maybe<&2, Psbt.Psbt>, c, Some{q}, None{}) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Some{q} == Some{p} : Maybe<&2, Psbt.Psbt>}:
  match c:
    case True{}:
      e
    case False{}:
      Empty.absurd({Some{q} == Some{p} : Maybe<&2, Psbt.Psbt>}, none_some(Psbt.Psbt, p, e))

def keep_some(+m: Maybe<&2, Psbt.Psbt>, +p: Psbt.Psbt, +e: {Psbt.keep(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {m == Some{p} : Maybe<&2, Psbt.Psbt>}:
  match m:
    case None{}:
      Empty.absurd({None{} == Some{p} : Maybe<&2, Psbt.Psbt>}, none_some(Psbt.Psbt, p, e))
    case Some{+q}:
      keep.k(Psbt.valid(q), q, p, e)

def c.outs(+m: Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +g: List<&2, Psbt.Entry>, +r2: List<&2, Nat>, +ins: List<&2, List<&2, Psbt.Entry>>, +r3: List<&2, Nat>, +no: Nat, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>},
  +eR: {r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, +eR2: {r2 == Btc.cat(Psbt.maps(ins), r3) : List<&2, Nat>}, +o3: Laws.Octets(r3),
  +em: {Psbt.rmaps(no, r3) == m : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}, +e: {Psbt.final.outs(g, ins, m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+outs, Con{+b, +t}}}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+outs, Nil{}}}:
      +eR3 = both_l({r3 == Btc.cat(Psbt.maps(outs), Nil{}) : List<&2, Nat>}, Laws.Octets(Nil{}), cn_maps(no, r3, outs, Nil{}, o3, em))
      +P : Psbt.Psbt = Psbt.Psbt{g, ins, outs}
      %some_inj(Psbt.Psbt, P, P, p, e) : {Psbt.serialize(_) == bs : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, bs, Btc.cat(pre, r), eA) : {Psbt.serialize(P) == _ : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, pre, Psbt.magic(), eP) : {Psbt.serialize(P) == Btc.cat(_, r) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, r, Btc.cat(Psbt.map(g), r2), eR) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), _) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, r2, Btc.cat(Psbt.maps(ins), r3), eR2) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), Btc.cat(Psbt.map(g), _)) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, r3, Btc.cat(Psbt.maps(outs), Nil{}), eR3) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), Btc.cat(Psbt.map(g), Btc.cat(Psbt.maps(ins), _))) : List<&2, Nat>}
      %MList.append_nil_sym(&2, Nat, Psbt.maps(outs)) : {Psbt.serialize(P) == Btc.cat(Psbt.magic(), Btc.cat(Psbt.map(g), Btc.cat(Psbt.maps(ins), _))) : List<&2, Nat>}
      {==}

def c.ins(+m: Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +g: List<&2, Psbt.Entry>, +r2: List<&2, Nat>, +ni: Nat, +no: Nat, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>},
  +eR: {r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, +o2: Laws.Octets(r2),
  +em: {Psbt.rmaps(ni, r2) == m : Maybe<&2, Btc.Got<List<&2, List<&2, Psbt.Entry>>>>}, +e: {Psbt.final.ins(g, no, m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+ins, +r3}}:
      +cs = cn_maps(ni, r2, ins, r3, o2, em)
      c.outs(Psbt.rmaps(no, r3), bs, pre, r, g, r2, ins, r3, no, p, eA, eP, eR,
        both_l({r2 == Btc.cat(Psbt.maps(ins), r3) : List<&2, Nat>}, Laws.Octets(r3), cs), both_r({r2 == Btc.cat(Psbt.maps(ins), r3) : List<&2, Nat>}, Laws.Octets(r3), cs), {==}, e)

def c.shape(+s: Maybe<&2, Psbt.Shape>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +g: List<&2, Psbt.Entry>, +r2: List<&2, Nat>, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>},
  +eR: {r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, +o2: Laws.Octets(r2), +e: {Psbt.body.shape(s, g, r2) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match s:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Psbt.Shape{+ni, +no}}:
      c.ins(Psbt.rmaps(ni, r2), bs, pre, r, g, r2, ni, no, p, eA, eP, eR, o2, {==}, e)

def c.body(+m: Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +eP: {pre == Psbt.magic() : List<&2, Nat>}, +o: Laws.Octets(r),
  +em: {Psbt.rmap(Btc.len(r), r) == m : Maybe<&2, Btc.Got<List<&2, Psbt.Entry>>>}, +e: {Psbt.body(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+g, +r2}}:
      +cm = cn_map(Btc.len(r), r, g, r2, o, em)
      c.shape(Psbt.shape(g), bs, pre, r, g, r2, p, eA, eP,
        both_l({r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, Laws.Octets(r2), cm), both_r({r == Btc.cat(Psbt.map(g), r2) : List<&2, Nat>}, Laws.Octets(r2), cm), e)

def c.magic(ok: Bool, +bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +p: Psbt.Psbt, +eA: {bs == Btc.cat(pre, r) : List<&2, Nat>}, +o: Laws.Octets(r),
  +es: {Psbt.same(pre, Psbt.magic()) == ok : Bool}, +e: {Psbt.rawparse.magic(ok, r) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match ok:
    case False{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case True{}:
      c.body(Psbt.rmap(Btc.len(r), r), bs, pre, r, p, eA, same_eq(pre, Psbt.magic(), es), o, {==}, e)

def c.cb(+bs: List<&2, Nat>, +pre: List<&2, Nat>, +r: List<&2, Nat>, +p: Psbt.Psbt, +cb: Laws.Both({bs == Btc.cat(pre, r) : List<&2, Nat>}, Laws.Both({Btc.len(pre) == 5n : Nat}, Laws.Octets(r))),
  +e: {Psbt.rawparse.magic(Psbt.same(pre, Psbt.magic()), r) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  (+eA, +rest) = cb
  (+el, +or) = rest
  c.magic(Psbt.same(pre, Psbt.magic()), bs, pre, r, p, eA, or, {==}, e)

def c.pre(+m: Maybe<&2, Btc.Got<List<&2, Nat>>>, +bs: List<&2, Nat>, +p: Psbt.Psbt, +o: Laws.Octets(bs), +em: {Btc.rbytes(5n, bs) == m : Maybe<&2, Btc.Got<List<&2, Nat>>>}, +e: {Psbt.rawparse.pre(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.serialize(p) == bs : List<&2, Nat>}:
  match m:
    case None{}:
      Empty.absurd({Psbt.serialize(p) == bs : List<&2, Nat>}, none_some(Psbt.Psbt, p, e))
    case Some{Btc.Got{+pre, +r}}:
      c.cb(bs, pre, r, p, cn_bytes(5n, bs, pre, r, o, em), e)

def Laws.psbt_canonical(bs, p, oct, h):
  c.pre(Btc.rbytes(5n, bs), bs, p, oct, {==}, keep_some(Psbt.rawparse(bs), p, h))

def not_true(c: Bool, +e: {Bool.not(c) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no(e))

def or_false(c: Bool, +d: Bool, +e: {Bool.or(c, d) == False{} : Bool}) -> Laws.Both({c == False{} : Bool}, {d == False{} : Bool}):
  match c:
    case False{}:
      ({==}, e)
    case True{}:
      Empty.absurd(Laws.Both({True{} == False{} : Bool}, {d == False{} : Bool}), no2(e))

def same_refl(+a: List<&2, Nat>) -> {Psbt.same(a, a) == True{} : Bool}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +s}:
      %MNat.is_eq_refl_sym(x) : {Bool.and(_, Psbt.same(s, s)) == True{} : Bool}
      same_refl(s)

def keep.v(c: Bool, +q: Psbt.Psbt, +p: Psbt.Psbt, +ec: {Psbt.valid(q) == c : Bool}, +e: {Bool.pick(Maybe<&2, Psbt.Psbt>, c, Some{q}, None{}) == Some{p} : Maybe<&2, Psbt.Psbt>}) ->
  {Psbt.valid(p) == True{} : Bool}:
  match c:
    case True{}:
      %some_inj(Psbt.Psbt, q, q, p, e) : {Psbt.valid(_) == True{} : Bool}
      ec
    case False{}:
      Empty.absurd({Psbt.valid(p) == True{} : Bool}, none_some(Psbt.Psbt, p, e))

def keep_valid(+m: Maybe<&2, Psbt.Psbt>, +p: Psbt.Psbt, +e: {Psbt.keep(m) == Some{p} : Maybe<&2, Psbt.Psbt>}) -> {Psbt.valid(p) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({Psbt.valid(p) == True{} : Bool}, none_some(Psbt.Psbt, p, e))
    case Some{+q}:
      keep.v(Psbt.valid(q), q, p, {==}, e)

def fresh.neq(+k: List<&2, Nat>, +k2: List<&2, Nat>, +e: {Psbt.same(k2, k) == False{} : Bool}) -> {k == k2 : List<&2, Nat>} -> Empty:
  +eq => no(Equal.trans(Bool, False{}, Psbt.same(k2, k2), True{},
    Equal.trans(Bool, False{}, Psbt.same(k2, k), Psbt.same(k2, k2), Equal.sym(Bool, Psbt.same(k2, k), False{}, e),
      Equal.cong(List<&2, Nat>, Bool, z => Psbt.same(k2, z), k, k2, eq)),
    same_refl(k2)))

def has_fresh(+k: List<&2, Nat>, +m: List<&2, Psbt.Entry>, +e: {Psbt.has(m, k) == False{} : Bool}) -> Laws.Fresh(k, m):
  match m:
    case Nil{}:
      Unit{}
    case Con{Psbt.Entry{+k2, +v}, +t}:
      +of = or_false(Psbt.same(k2, k), Psbt.has(t, k), e)
      (fresh.neq(k, k2, both_l({Psbt.same(k2, k) == False{} : Bool}, {Psbt.has(t, k) == False{} : Bool}, of)),
        has_fresh(k, t, both_r({Psbt.same(k2, k) == False{} : Bool}, {Psbt.has(t, k) == False{} : Bool}, of)))

def ok_distinct(+w: Nat, +m: List<&2, Psbt.Entry>, +e: {Psbt.map.ok(w, m) == True{} : Bool}) -> Laws.Distinct(m):
  match m:
    case Nil{}:
      Unit{}
    case Con{Psbt.Entry{Nil{}, +v}, +t}:
      Empty.absurd(Laws.Distinct(Con{Psbt.Entry{Nil{}, v}, t}), no(e))
    case Con{Psbt.Entry{Con{+ty, +kd}, +v}, +t}:
      +a = and_true(Bool.not(Psbt.has(t, Con{ty, kd})), Bool.and(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t)), e)
      +b = and_true(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t),
        both_r({Bool.not(Psbt.has(t, Con{ty, kd})) == True{} : Bool}, {Bool.and(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t)) == True{} : Bool}, a))
      (has_fresh(Con{ty, kd}, t, not_true(Psbt.has(t, Con{ty, kd}),
          both_l({Bool.not(Psbt.has(t, Con{ty, kd})) == True{} : Bool}, {Bool.and(Psbt.typed.ok(w, ty, kd, v), Psbt.map.ok(w, t)) == True{} : Bool}, a))),
        ok_distinct(w, t, both_r({Psbt.typed.ok(w, ty, kd, v) == True{} : Bool}, {Psbt.map.ok(w, t) == True{} : Bool}, b)))

def oks_distinct(+w: Nat, +ms: List<&2, List<&2, Psbt.Entry>>, +e: {Psbt.maps.ok(w, ms) == True{} : Bool}) -> Laws.AllDistinct(ms):
  match ms:
    case Nil{}:
      Unit{}
    case Con{+m, +t}:
      +a = and_true(Psbt.map.ok(w, m), Psbt.maps.ok(w, t), e)
      (ok_distinct(w, m, both_l({Psbt.map.ok(w, m) == True{} : Bool}, {Psbt.maps.ok(w, t) == True{} : Bool}, a)),
        oks_distinct(w, t, both_r({Psbt.map.ok(w, m) == True{} : Bool}, {Psbt.maps.ok(w, t) == True{} : Bool}, a)))

def valid_parts(+g: List<&2, Psbt.Entry>, +ins: List<&2, List<&2, Psbt.Entry>>, +outs: List<&2, List<&2, Psbt.Entry>>, +e: {Psbt.valid(Psbt.Psbt{g, ins, outs}) == True{} : Bool}) ->
  Laws.Both({Psbt.map.ok(0n, g) == True{} : Bool}, Laws.Both({Psbt.maps.ok(1n, ins) == True{} : Bool}, {Psbt.maps.ok(2n, outs) == True{} : Bool})):
  +a = and_true(Psbt.has(g, [0n]), Bool.and(Psbt.map.ok(0n, g), Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs))), e)
  +r1 = both_r({Psbt.has(g, [0n]) == True{} : Bool}, {Bool.and(Psbt.map.ok(0n, g), Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs))) == True{} : Bool}, a)
  +b = and_true(Psbt.map.ok(0n, g), Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs)), r1)
  +r2 = both_r({Psbt.map.ok(0n, g) == True{} : Bool}, {Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs)) == True{} : Bool}, b)
  (both_l({Psbt.map.ok(0n, g) == True{} : Bool}, {Bool.and(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs)) == True{} : Bool}, b),
    and_true(Psbt.maps.ok(1n, ins), Psbt.maps.ok(2n, outs), r2))

def distinct.parts(+g: List<&2, Psbt.Entry>, +ins: List<&2, List<&2, Psbt.Entry>>, +outs: List<&2, List<&2, Psbt.Entry>>, +v: Laws.Both({Psbt.map.ok(0n, g) == True{} : Bool}, Laws.Both({Psbt.maps.ok(1n, ins) == True{} : Bool}, {Psbt.maps.ok(2n, outs) == True{} : Bool}))) -> Laws.PsbtDistinct(Psbt.Psbt{g, ins, outs}):
  (+eg, +rest) = v
  (+ei, +eo) = rest
  (ok_distinct(0n, g, eg), oks_distinct(1n, ins, ei), oks_distinct(2n, outs, eo))

def distinct.top(+p: Psbt.Psbt, +e: {Psbt.valid(p) == True{} : Bool}) -> Laws.PsbtDistinct(p):
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      distinct.parts(g, ins, outs, valid_parts(g, ins, outs, e))

def Laws.psbt_distinct(bs, p, h):
  distinct.top(p, keep_valid(Psbt.rawparse(bs), p, h))

def no_scripts_bare(+xs: List<&2, Btc.TxIn>, +e: {Psbt.no_scripts(xs) == True{} : Bool}) -> Laws.Bare(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Btc.TxIn{+o, Nil{}, +q, Nil{}}, +t}:
      ({==}, {==}, no_scripts_bare(t, e))
    case Con{Btc.TxIn{+o, Nil{}, +q, Con{+w, +ws}}, +t}:
      Empty.absurd(Laws.Bare(Con{Btc.TxIn{o, Nil{}, q, Con{w, ws}}, t}), no(e))
    case Con{Btc.TxIn{+o, Con{+a, +as}, +q, +w}, +t}:
      Empty.absurd(Laws.Bare(Con{Btc.TxIn{o, Con{a, as}, q, w}, t}), no(e))

def map_tail_ok(+ty: Nat, +kd: List<&2, Nat>, +v: List<&2, Nat>, +t: List<&2, Psbt.Entry>, +e: {Psbt.map.ok(0n, Con{Psbt.Entry{Con{ty, kd}, v}, t}) == True{} : Bool}) ->
  Laws.Both({Psbt.typed.ok(0n, ty, kd, v) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}):
  +a = and_true(Bool.not(Psbt.has(t, Con{ty, kd})), Bool.and(Psbt.typed.ok(0n, ty, kd, v), Psbt.map.ok(0n, t)), e)
  and_true(Psbt.typed.ok(0n, ty, kd, v), Psbt.map.ok(0n, t),
    both_r({Bool.not(Psbt.has(t, Con{ty, kd})) == True{} : Bool}, {Bool.and(Psbt.typed.ok(0n, ty, kd, v), Psbt.map.ok(0n, t)) == True{} : Bool}, a))

# The global entry with key 0x00 holds an unsigned transaction that passed the checks.
def get_ok(+g: List<&2, Psbt.Entry>, +v: List<&2, Nat>, +ok: {Psbt.map.ok(0n, g) == True{} : Bool}, +e: {Psbt.get(g, [0n]) == Some{v} : Maybe<&2, List<&2, Nat>>}) -> {Psbt.unsigned.ok(Psbt.unsigned(v)) == True{} : Bool}:
  match g:
    case Nil{}:
      Empty.absurd({Psbt.unsigned.ok(Psbt.unsigned(v)) == True{} : Bool}, none_some(List<&2, Nat>, v, e))
    case Con{Psbt.Entry{Nil{}, +v2}, +t}:
      Empty.absurd({Psbt.unsigned.ok(Psbt.unsigned(v)) == True{} : Bool}, no(ok))
    case Con{Psbt.Entry{Con{0n, Nil{}}, +v2}, +t}:
      %some_inj(List<&2, Nat>, v2, v2, v, e) : {Psbt.unsigned.ok(Psbt.unsigned(_)) == True{} : Bool}
      both_l({Psbt.typed.ok(0n, 0n, Nil{}, v2) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}, map_tail_ok(0n, Nil{}, v2, t, ok))
    case Con{Psbt.Entry{Con{0n, Con{+y, +kt}}, +v2}, +t}:
      get_ok(t, v, both_r({Psbt.typed.ok(0n, 0n, Con{y, kt}, v2) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}, map_tail_ok(0n, Con{y, kt}, v2, t, ok)), e)
    case Con{Psbt.Entry{Con{1n+z, +kd}, +v2}, +t}:
      get_ok(t, v, both_r({Psbt.typed.ok(0n, 1n+z, kd, v2) == True{} : Bool}, {Psbt.map.ok(0n, t) == True{} : Bool}, map_tail_ok(1n+z, kd, v2, t, ok)), e)

def unsigned.tx_bare(+tx: Btc.Tx, +h: {Psbt.unsigned.ok(Some{tx}) == True{} : Bool}) -> Laws.Bare(Btc.inputs(tx)):
  match tx:
    case Btc.Tx{+ver, +xs, +ys, +lt}:
      no_scripts_bare(xs, h)

def unsigned.fin(+m: Maybe<&2, Btc.Tx>, +tx: Btc.Tx, +h1: {Psbt.unsigned.ok(m) == True{} : Bool}, +h2: {m == Some{tx} : Maybe<&2, Btc.Tx>}) -> Laws.Bare(Btc.inputs(tx)):
  +h3 = Equal.trans(Bool, Psbt.unsigned.ok(Some{tx}), Psbt.unsigned.ok(m), True{},
    Equal.cong(Maybe<&2, Btc.Tx>, Bool, z => Psbt.unsigned.ok(z), Some{tx}, m, Equal.sym(Maybe<&2, Btc.Tx>, m, Some{tx}, h2)), h1)
  unsigned.tx_bare(tx, h3)

def unsigned.m(+m: Maybe<&2, List<&2, Nat>>, +g: List<&2, Psbt.Entry>, +tx: Btc.Tx, +okg: {Psbt.map.ok(0n, g) == True{} : Bool}, +em: {Psbt.get(g, [0n]) == m : Maybe<&2, List<&2, Nat>>},
  +e: {Psbt.tx.of(m) == Some{tx} : Maybe<&2, Btc.Tx>}) -> Laws.Bare(Btc.inputs(tx)):
  match m:
    case None{}:
      Empty.absurd(Laws.Bare(Btc.inputs(tx)), none_some(Btc.Tx, tx, e))
    case Some{+v}:
      unsigned.fin(Psbt.unsigned(v), tx, get_ok(g, v, okg, em), e)

def unsigned.top(+p: Psbt.Psbt, +tx: Btc.Tx, +ev: {Psbt.valid(p) == True{} : Bool}, +e: {Psbt.tx(p) == Some{tx} : Maybe<&2, Btc.Tx>}) -> Laws.Bare(Btc.inputs(tx)):
  match p:
    case Psbt.Psbt{+g, +ins, +outs}:
      unsigned.m(Psbt.get(g, [0n]), g, tx,
        both_l({Psbt.map.ok(0n, g) == True{} : Bool}, Laws.Both({Psbt.maps.ok(1n, ins) == True{} : Bool}, {Psbt.maps.ok(2n, outs) == True{} : Bool}), valid_parts(g, ins, outs, ev)),
        {==}, e)

def Laws.psbt_unsigned(bs, p, tx, h, e):
  unsigned.top(p, tx, keep_valid(Psbt.rawparse(bs), p, h), e)

# The input map that the finalizer leaves for one signer.
def fx.fmap(s: Laws.Signer) -> List<&2, Psbt.Entry>:
  match s:
    case Laws.TapKey{+sig}:
      [Psbt.Entry{[8n], Btc.witness([sig])}]
    case Laws.Wpkh{+sig, +pk, +a, +h}:
      [Psbt.Entry{[1n], Btc.txout(Laws.wpkh.out(a, h))}, Psbt.Entry{[8n], Btc.witness([sig, pk])}]

def fx.fmaps(ss: List<&2, Laws.Signer>) -> List<&2, List<&2, Psbt.Entry>>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{+s, t}:
      Con{fx.fmap(s), fx.fmaps(t)}

def fx.utxo(+o: Btc.TxOut, +h: Laws.Out(o)) -> {Psbt.wutxo.of(Some{Btc.txout(o)}) == Some{o} : Maybe<&2, Btc.TxOut>}:
  %MList.append_nil(&2, Nat, Btc.txout(o)) : {Psbt.whole(Btc.TxOut, Btc.rtxout(_)) == Some{o} : Maybe<&2, Btc.TxOut>}
  %Equal.sym(Maybe<&2, Btc.Got<Btc.TxOut>>, Btc.rtxout(Btc.cat(Btc.txout(o), Nil{})), G(Btc.TxOut, o, Nil{}), rt_txout(o, Nil{}, h)) : {Psbt.whole(Btc.TxOut, _) == Some{o} : Maybe<&2, Btc.TxOut>}
  {==}

def fx.pick(c: Bool, +x: List<&2, Psbt.Entry>, +e: {c == True{} : Bool}) -> {Bool.pick(Maybe<&2, List<&2, Psbt.Entry>>, c, Some{x}, None{}) == Some{x} : Maybe<&2, List<&2, Psbt.Entry>>}:
  match c:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.pick(Maybe<&2, List<&2, Psbt.Entry>>, False{}, Some{x}, None{}) == Some{x} : Maybe<&2, List<&2, Psbt.Entry>>}, no(e))

def fx.len20(+h: List<&2, Nat>, +e: {Btc.len(h) == 20n : Nat}) -> {Nat.is_eq(Btc.len(h), 20n) == True{} : Bool}:
  %Equal.sym(Nat, Btc.len(h), 20n, e) : {Nat.is_eq(_, 20n) == True{} : Bool}
  {==}

# The finalizer turns each signer's map into its witness entry.
def fx.fin1(+s: Laws.Signer, +ok: Laws.SignerOK(s)) -> {Psbt.in.finalize(Laws.signed.map(s)) == Some{fx.fmap(s)} : Maybe<&2, List<&2, Psbt.Entry>>}:
  match s:
    case Laws.TapKey{+sig}:
      {==}
    case Laws.Wpkh{+sig, +pk, +a, +h}:
      (+st, +rest) = ok
      (+out, +hl) = rest
      +m = Laws.signed.map(Laws.Wpkh{sig, pk, a, h})
      %Equal.sym(Maybe<&2, Btc.TxOut>, Psbt.wutxo.of(Some{Btc.txout(Laws.wpkh.out(a, h))}), Some{Laws.wpkh.out(a, h)}, fx.utxo(Laws.wpkh.out(a, h), out)) : {Psbt.fin.wpkh(_, [Psbt.PartialSig{pk, sig}], m) == Some{fx.fmap(Laws.Wpkh{sig, pk, a, h})} : Maybe<&2, List<&2, Psbt.Entry>>}
      fx.pick(Psbt.p2wpkh(Con{0n, Con{20n, h}}), fx.fmap(Laws.Wpkh{sig, pk, a, h}), fx.len20(h, hl))

def fx.all(+ss: List<&2, Laws.Signer>, +ok: Laws.SignersOK(ss)) -> {Psbt.fin.all(Laws.signed.maps(ss)) == Some{fx.fmaps(ss)} : Maybe<&2, List<&2, List<&2, Psbt.Entry>>>}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      (+o1, +ot) = ok
      %Equal.sym(Maybe<&2, List<&2, Psbt.Entry>>, Psbt.in.finalize(Laws.signed.map(s)), Some{fx.fmap(s)}, fx.fin1(s, o1)) : {Psbt.fin.cons(List<&2, Psbt.Entry>, _, Psbt.fin.all(Laws.signed.maps(t))) == Some{fx.fmaps(Con{s, t})} : Maybe<&2, List<&2, List<&2, Psbt.Entry>>>}
      %Equal.sym(Maybe<&2, List<&2, List<&2, Psbt.Entry>>>, Psbt.fin.all(Laws.signed.maps(t)), Some{fx.fmaps(t)}, fx.all(t, ot)) : {Psbt.fin.cons(List<&2, Psbt.Entry>, Some{fx.fmap(s)}, _) == Some{fx.fmaps(Con{s, t})} : Maybe<&2, List<&2, List<&2, Psbt.Entry>>>}
      {==}

def fx.wit(+ws: List<&2, List<&2, Nat>>, +st: Laws.Stack(ws)) -> {Psbt.wit.of(Btc.rwitness(Btc.witness(ws))) == ws : List<&2, List<&2, Nat>>}:
  %MList.append_nil(&2, Nat, Btc.witness(ws)) : {Psbt.wit.of(Btc.rwitness(_)) == ws : List<&2, List<&2, Nat>>}
  %Equal.sym(Maybe<&2, Btc.Got<List<&2, List<&2, Nat>>>>, Btc.rwitness(Btc.cat(Btc.witness(ws), Nil{})), G(List<&2, List<&2, Nat>>, ws, Nil{}), rt_witness(ws, Nil{}, st)) : {Psbt.wit.of(_) == ws : List<&2, List<&2, Nat>>}
  {==}

def fx.in1(+p: Btc.OutPoint, +q: Nat, +s: Laws.Signer, +ok: Laws.SignerOK(s), +xt: List<&2, Btc.TxIn>, +t: List<&2, Laws.Signer>,
  +ih: {Psbt.ext.ins(xt, fx.fmaps(t)) == Some{Laws.witnessed(xt, t)} : Maybe<&2, List<&2, Btc.TxIn>>}) ->
  {Psbt.ext.in(p, q, Psbt.get(fx.fmap(s), [7n]), Psbt.get(fx.fmap(s), [8n]), Psbt.ext.ins(xt, fx.fmaps(t))) == Some{Con{Btc.TxIn{p, Nil{}, q, Laws.stack.of(s)}, Laws.witnessed(xt, t)}} : Maybe<&2, List<&2, Btc.TxIn>>}:
  match s:
    case Laws.TapKey{+sig}:
      +R = {Some{Con{Btc.TxIn{p, Nil{}, q, [sig]}, Laws.witnessed(xt, t)}} : Maybe<&2, List<&2, Btc.TxIn>>}
      %Equal.sym(Maybe<&2, List<&2, Btc.TxIn>>, Psbt.ext.ins(xt, fx.fmaps(t)), Some{Laws.witnessed(xt, t)}, ih) : {Psbt.fin.cons(Btc.TxIn, Some{Btc.TxIn{p, Nil{}, q, Psbt.wit.of(Btc.rwitness(Btc.witness([sig])))}}, _) == R : Maybe<&2, List<&2, Btc.TxIn>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Psbt.wit.of(Btc.rwitness(Btc.witness([sig]))), [sig], fx.wit([sig], ok)) : {Psbt.fin.cons(Btc.TxIn, Some{Btc.TxIn{p, Nil{}, q, _}}, Some{Laws.witnessed(xt, t)}) == R : Maybe<&2, List<&2, Btc.TxIn>>}
      {==}
    case Laws.Wpkh{+sig, +pk, +a, +h}:
      (+st, +rest) = ok
      +R = {Some{Con{Btc.TxIn{p, Nil{}, q, [sig, pk]}, Laws.witnessed(xt, t)}} : Maybe<&2, List<&2, Btc.TxIn>>}
      %Equal.sym(Maybe<&2, List<&2, Btc.TxIn>>, Psbt.ext.ins(xt, fx.fmaps(t)), Some{Laws.witnessed(xt, t)}, ih) : {Psbt.fin.cons(Btc.TxIn, Some{Btc.TxIn{p, Nil{}, q, Psbt.wit.of(Btc.rwitness(Btc.witness([sig, pk])))}}, _) == R : Maybe<&2, List<&2, Btc.TxIn>>}
      %Equal.sym(List<&2, List<&2, Nat>>, Psbt.wit.of(Btc.rwitness(Btc.witness([sig, pk]))), [sig, pk], fx.wit([sig, pk], st)) : {Psbt.fin.cons(Btc.TxIn, Some{Btc.TxIn{p, Nil{}, q, _}}, Some{Laws.witnessed(xt, t)}) == R : Maybe<&2, List<&2, Btc.TxIn>>}
      {==}

def fx.zs(+k: Nat, +e: {0n == 1n+k : Nat}) -> Empty:
  MNat.zero_ne_succ(k)(e)

# Extraction reads each finalized witness back into its input.
def fx.ins(+xs: List<&2, Btc.TxIn>, +ss: List<&2, Laws.Signer>, +ok: Laws.SignersOK(ss), +n: {Btc.count(Btc.TxIn, xs) == Btc.count(Laws.Signer, ss) : Nat}) ->
  {Psbt.ext.ins(xs, fx.fmaps(ss)) == Some{Laws.witnessed(xs, ss)} : Maybe<&2, List<&2, Btc.TxIn>>}:
  match xs ss:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{+s, +t}:
      Empty.absurd({Psbt.ext.ins(Nil{}, fx.fmaps(Con{s, t})) == Some{Laws.witnessed(Nil{}, Con{s, t})} : Maybe<&2, List<&2, Btc.TxIn>>}, fx.zs(Btc.count(Laws.Signer, t), n))
    case Con{+x, +xt} Nil{}:
      Empty.absurd({Psbt.ext.ins(Con{x, xt}, Nil{}) == Some{Laws.witnessed(Con{x, xt}, Nil{})} : Maybe<&2, List<&2, Btc.TxIn>>}, fx.zs(Btc.count(Btc.TxIn, xt), Equal.sym(Nat, 1n+Btc.count(Btc.TxIn, xt), 0n, n)))
    case Con{Btc.TxIn{+p, +sc, +q, +w}, +xt} Con{+s, +t}:
      (+o1, +ot) = ok
      +ih = fx.ins(xt, t, ot, MNat.succ_inj(Btc.count(Btc.TxIn, xt), Btc.count(Laws.Signer, t), n))
      fx.in1(p, q, s, o1, xt, t, ih)

def fx.tx(m: Maybe<&2, Btc.Tx>, +v: Nat, +xs: List<&2, Btc.TxIn>, +ys: List<&2, Btc.TxOut>, +lt: Nat, +fs: List<&2, List<&2, Psbt.Entry>>, +W: List<&2, Btc.TxIn>,
  +e: {m == Some{Btc.Tx{v, xs, ys, lt}} : Maybe<&2, Btc.Tx>}, +hw: {Psbt.ext.ins(xs, fs) == Some{W} : Maybe<&2, List<&2, Btc.TxIn>>}) ->
  {Psbt.ext.tx(m, fs) == Some{Btc.Tx{v, W, ys, lt}} : Maybe<&2, Btc.Tx>}:
  %Equal.sym(Maybe<&2, Btc.Tx>, m, Some{Btc.Tx{v, xs, ys, lt}}, e) : {Psbt.ext.tx(_, fs) == Some{Btc.Tx{v, W, ys, lt}} : Maybe<&2, Btc.Tx>}
  %Equal.sym(Maybe<&2, List<&2, Btc.TxIn>>, Psbt.ext.ins(xs, fs), Some{W}, hw) : {Psbt.ext.wrap(v, ys, lt, _) == Some{Btc.Tx{v, W, ys, lt}} : Maybe<&2, Btc.Tx>}
  {==}

def Laws.finalize_extract(g, ss, outs, v, xs, ys, lt, ok, n, e):
  +F = fx.fmaps(ss)
  %Equal.sym(Maybe<&2, List<&2, List<&2, Psbt.Entry>>>, Psbt.fin.all(Laws.signed.maps(ss)), Some{F}, fx.all(ss, ok)) : {Laws.fin.extract(Psbt.fin.of(g, outs, _)) == Some{Btc.Tx{v, Laws.witnessed(xs, ss), ys, lt}} : Maybe<&2, Btc.Tx>}
  fx.tx(Psbt.tx.of(Psbt.get(g, [0n])), v, xs, ys, lt, F, Laws.witnessed(xs, ss), e, fx.ins(xs, ss, ok, n))

def fx.keeps(+g: List<&2, Psbt.Entry>, +outs: List<&2, List<&2, Psbt.Entry>>, m: Maybe<&2, List<&2, List<&2, Psbt.Entry>>>, +q: Psbt.Psbt, +h: {Psbt.fin.of(g, outs, m) == Some{q} : Maybe<&2, Psbt.Psbt>}) ->
  {Psbt.Psbt{g, Laws.ins.of(q), outs} == q : Psbt.Psbt}:
  match m:
    case None{}:
      Empty.absurd({Psbt.Psbt{g, Laws.ins.of(q), outs} == q : Psbt.Psbt}, none_some(Psbt.Psbt, q, h))
    case Some{+ms}:
      %some_inj(Psbt.Psbt, q, Psbt.Psbt{g, ms, outs}, q, h) : {Psbt.Psbt{g, Laws.ins.of(_), outs} == _ : Psbt.Psbt}
      {==}

def Laws.finalize_keeps(g, ins, outs, q, h):
  fx.keeps(g, outs, Psbt.fin.all(ins), q, h)

# Every item is a bit, 0 or 1.
def Bits(bs: List<&2, Nat>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, +t}:
      Laws.Both(MNat.lt(b, 2n), Bits(t))

def bits_len(+w: Nat, +x: Nat) -> {Btc.len(Addr.bits(w, x)) == w : Nat}:
  match w:
    case 0n:
      {==}
    case 1n+k:
      %Equal.sym(Nat, Btc.len(Addr.bits(k, Nat.mod(x, Addr.pow2(k)))), k, bits_len(k, Nat.mod(x, Addr.pow2(k)))) : {1n+_ == 1n+k : Nat}
      {==}

def val_bits(+w: Nat, +x: Nat, +h: MNat.lt(x, Addr.pow2(w))) -> {Addr.value(Addr.bits(w, x)) == x : Nat}:
  match w x:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Empty.absurd({Addr.value(Addr.bits(0n, 1n+y)) == 1n+y : Nat}, MNat.lt_zero(y, MNat.lt_of_succ_lt_succ(y, 0n, h)))
    case 1n+k _:
      +P = Addr.pow2(k)
      +m = Nat.mod(x, P)
      %Equal.sym(Nat, Btc.len(Addr.bits(k, m)), k, bits_len(k, m)) :
        {Nat.add(Nat.mul(Nat.div(x, P), Addr.pow2(_)), Addr.value(Addr.bits(k, m))) == x : Nat}
      %Equal.sym(Nat, Addr.value(Addr.bits(k, m)), m, val_bits(k, m, MNat.mod_lt(x, Addr.pm(k)))) :
        {Nat.add(Nat.mul(Nat.div(x, P), P), _) == x : Nat}
      MNat.div_mod_eq(x, Addr.pm(k))

def val_lt.b(b: Nat, +t: List<&2, Nat>, +h0: MNat.lt(b, 2n), +ih: MNat.lt(Addr.value(t), Addr.pow2(Btc.len(t)))) ->
  MNat.lt(Nat.add(Nat.mul(b, Addr.pow2(Btc.len(t))), Addr.value(t)), Nat.add(Addr.pow2(Btc.len(t)), Addr.pow2(Btc.len(t)))):
  match b:
    case 0n:
      +P = Addr.pow2(Btc.len(t))
      MNat.lt_of_lt_of_le(Addr.value(t), P, Nat.add(P, P), ih, MNat.le_add_right(P, P))
    case 1n:
      +P = Addr.pow2(Btc.len(t))
      %MNat.add_zero_sym(P) : MNat.lt(Nat.add(_, Addr.value(t)), Nat.add(P, P))
      MNat.add_lt_add_left(Addr.value(t), P, P, ih)
    case 2n+k:
      +P = Addr.pow2(Btc.len(t))
      Empty.absurd(MNat.lt(Nat.add(Nat.mul(2n+k, P), Addr.value(t)), Nat.add(P, P)), MNat.lt_zero(k, MNat.lt_of_succ_lt_succ(k, 0n, MNat.lt_of_succ_lt_succ(1n+k, 1n, h0))))

# Bits have a value below 2 to their count.
def val_lt(+t: List<&2, Nat>, +hb: Bits(t)) -> MNat.lt(Addr.value(t), Addr.pow2(Btc.len(t))):
  match t:
    case Nil{}:
      {==}
    case Con{+b, +u}:
      (+h0, +hu) = hb
      val_lt.b(b, u, h0, val_lt(u, hu))

def div_eq(+b: Nat, +v: Nat, +q: Nat, +hv: MNat.lt(v, 1n+q)) -> {Nat.div(Nat.add(Nat.mul(b, 1n+q), v), 1n+q) == b : Nat}:
  %MNat.add_comm(v, Nat.mul(b, 1n+q)) : {Nat.div(_, 1n+q) == b : Nat}
  %MNat.add_mul_div_right_sym(v, b, q) : {_ == b : Nat}
  %Equal.sym(Nat, Nat.div(v, 1n+q), 0n, MNat.div_eq_zero_of_le(v, q, MNat.le_of_lt_succ(v, q, hv))) : {Nat.add(_, b) == b : Nat}
  {==}

def mod_eq(+b: Nat, +v: Nat, +q: Nat, +hv: MNat.lt(v, 1n+q)) -> {Nat.mod(Nat.add(Nat.mul(b, 1n+q), v), 1n+q) == v : Nat}:
  %MNat.add_comm(v, Nat.mul(b, 1n+q)) : {Nat.mod(_, 1n+q) == v : Nat}
  %MNat.add_mul_mod_self_right_sym(v, 1n+q, b) : {_ == v : Nat}
  MNat.mod_eq_of_lt(v, 1n+q, hv)

# Bits read back from their value.
def bits_val(+bs: List<&2, Nat>, +hb: Bits(bs)) -> {Addr.bits(Btc.len(bs), Addr.value(bs)) == bs : List<&2, Nat>}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +t}:
      (+h0, +ht) = hb
      +q = Addr.pm(Btc.len(t))
      +v = Addr.value(t)
      +hv = val_lt(t, ht)
      %Equal.sym(Nat, Nat.div(Nat.add(Nat.mul(b, 1n+q), v), 1n+q), b, div_eq(b, v, q, hv)) :
        {Con{_, Addr.bits(Btc.len(t), Nat.mod(Nat.add(Nat.mul(b, 1n+q), v), 1n+q))} == Con{b, t} : List<&2, Nat>}
      %Equal.sym(Nat, Nat.mod(Nat.add(Nat.mul(b, 1n+q), v), 1n+q), v, mod_eq(b, v, q, hv)) :
        {Con{b, Addr.bits(Btc.len(t), _)} == Con{b, t} : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, Addr.bits(Btc.len(t), v), t, bits_val(t, ht)) : {Con{b, _} == Con{b, t} : List<&2, Nat>}
      {==}

def conc(gs: List<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{+g, t}:
      Btc.cat(g, conc(t))

def bmap(+w: Nat, ds: List<&2, Nat>) -> List<&2, List<&2, Nat>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, t}:
      Con{Addr.bits(w, d), bmap(w, t)}

def AllLen(+n: Nat, gs: List<&2, List<&2, Nat>>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{+g, t}:
      Laws.Both({Btc.len(g) == n : Nat}, AllLen(n, t))

def AllBits(gs: List<&2, List<&2, Nat>>) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{+g, t}:
      Laws.Both(Bits(g), AllBits(t))

def rbytes_short(+n: Nat, +xs: List<&2, Nat>, +h: MNat.lt(Btc.len(xs), n)) -> {Btc.rbytes(n, xs) == None{} : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  match n xs:
    case 0n _:
      Empty.absurd({Btc.rbytes(0n, xs) == None{} : Maybe<&2, Btc.Got<List<&2, Nat>>>}, MNat.lt_zero(Btc.len(xs), h))
    case 1n+k Nil{}:
      {==}
    case 1n+k Con{+x, +t}:
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(k, t), None{}, rbytes_short(k, t, MNat.lt_of_succ_lt_succ(Btc.len(t), k, h))) : {Btc.rbytes.cons(x, _) == None{} : Maybe<&2, Btc.Got<List<&2, Nat>>>}
      {==}

def rbytes_none.c(+m: Maybe<&2, Btc.Got<List<&2, Nat>>>, +x: Nat, +e: {Btc.rbytes.cons(x, m) == None{} : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> {m == None{} : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  match m:
    case None{}:
      {==}
    case Some{Btc.Got{+zs, +r}}:
      Empty.absurd({Some{Btc.Got{zs, r}} == None{} : Maybe<&2, Btc.Got<List<&2, Nat>>>}, none_some(Btc.Got<List<&2, Nat>>, Btc.Got{Con{x, zs}, r}, Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes.cons(x, Some{Btc.Got{zs, r}}), None{}, e)))

def rbytes_none(+n: Nat, +xs: List<&2, Nat>, +e: {Btc.rbytes(n, xs) == None{} : Maybe<&2, Btc.Got<List<&2, Nat>>>}) -> MNat.lt(Btc.len(xs), n):
  match n xs:
    case 0n _:
      Empty.absurd(MNat.lt(Btc.len(xs), 0n), none_some(Btc.Got<List<&2, Nat>>, Btc.Got{Nil{}, xs}, Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(0n, xs), None{}, e)))
    case 1n+k Nil{}:
      {==}
    case 1n+k Con{+x, +t}:
      MNat.succ_lt_succ(Btc.len(t), k, rbytes_none(k, t, rbytes_none.c(Btc.rbytes(k, t), x, e)))

def rb_split.c(+m: Maybe<&2, Btc.Got<List<&2, Nat>>>, +x: Nat, +k: Nat, +t: List<&2, Nat>, +ys: List<&2, Nat>, +r: List<&2, Nat>, +em: {Btc.rbytes(k, t) == m : Maybe<&2, Btc.Got<List<&2, Nat>>>},
  +e: {Btc.rbytes.cons(x, m) == G(List<&2, Nat>, ys, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>},
  ih: @zs:List<&2, Nat> -> @s:List<&2, Nat> -> {Btc.rbytes(k, t) == G(List<&2, Nat>, zs, s) : Maybe<&2, Btc.Got<List<&2, Nat>>>} -> Laws.Both({t == Btc.cat(zs, s) : List<&2, Nat>}, {Btc.len(zs) == k : Nat})) ->
  Laws.Both({Con{x, t} == Btc.cat(ys, r) : List<&2, Nat>}, {Btc.len(ys) == 1n+k : Nat}):
  match m:
    case None{}:
      Empty.absurd(Laws.Both({Con{x, t} == Btc.cat(ys, r) : List<&2, Nat>}, {Btc.len(ys) == 1n+k : Nat}), none_some(Btc.Got<List<&2, Nat>>, Btc.Got{ys, r}, e))
    case Some{Btc.Got{+zs, +s}}:
      +ii = ih(zs, s, em)
      +et = both_l({t == Btc.cat(zs, s) : List<&2, Nat>}, {Btc.len(zs) == k : Nat}, ii)
      +el = both_r({t == Btc.cat(zs, s) : List<&2, Nat>}, {Btc.len(zs) == k : Nat}, ii)
      %got_val(List<&2, Nat>, Nil{}, Con{x, zs}, s, ys, r, e) : Laws.Both({Con{x, t} == Btc.cat(_, r) : List<&2, Nat>}, {Btc.len(_) == 1n+k : Nat})
      %got_rest(List<&2, Nat>, Nil{}, Con{x, zs}, s, ys, r, e) : Laws.Both({Con{x, t} == Btc.cat(Con{x, zs}, _) : List<&2, Nat>}, {Btc.len(Con{x, zs}) == 1n+k : Nat})
      %Equal.sym(List<&2, Nat>, t, Btc.cat(zs, s), et) : Laws.Both({Con{x, _} == Btc.cat(Con{x, zs}, s) : List<&2, Nat>}, {Btc.len(Con{x, zs}) == 1n+k : Nat})
      %Equal.sym(Nat, Btc.len(zs), k, el) : Laws.Both({Con{x, Btc.cat(zs, s)} == Btc.cat(Con{x, zs}, s) : List<&2, Nat>}, {1n+_ == 1n+k : Nat})
      ({==}, {==})

# n items split off by rbytes are a prefix of length n.
def rb_split(+n: Nat, +xs: List<&2, Nat>, +ys: List<&2, Nat>, +r: List<&2, Nat>, +e: {Btc.rbytes(n, xs) == G(List<&2, Nat>, ys, r) : Maybe<&2, Btc.Got<List<&2, Nat>>>}) ->
  Laws.Both({xs == Btc.cat(ys, r) : List<&2, Nat>}, {Btc.len(ys) == n : Nat}):
  match n xs:
    case 0n _:
      %got_val(List<&2, Nat>, Nil{}, Nil{}, xs, ys, r, e) : Laws.Both({xs == Btc.cat(_, r) : List<&2, Nat>}, {Btc.len(_) == 0n : Nat})
      %got_rest(List<&2, Nat>, Nil{}, Nil{}, xs, ys, r, e) : Laws.Both({xs == Btc.cat(Nil{}, _) : List<&2, Nat>}, {Btc.len(Nil{}) == 0n : Nat})
      ({==}, {==})
    case 1n+k Nil{}:
      Empty.absurd(Laws.Both({Nil{} == Btc.cat(ys, r) : List<&2, Nat>}, {Btc.len(ys) == 1n+k : Nat}), none_some(Btc.Got<List<&2, Nat>>, Btc.Got{ys, r}, e))
    case 1n+k Con{+x, +t}:
      rb_split.c(Btc.rbytes(k, t), x, k, t, ys, r, {==}, e, +zs => +s => +es => rb_split(k, t, zs, s, es))

def stream_conc(+w: Nat, +ds: List<&2, Nat>) -> {Addr.stream(w, ds) == conc(bmap(w, ds)) : List<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      %Equal.sym(List<&2, Nat>, Addr.stream(w, t), conc(bmap(w, t)), stream_conc(w, t)) : {Btc.cat(Addr.bits(w, d), _) == Btc.cat(Addr.bits(w, d), conc(bmap(w, t))) : List<&2, Nat>}
      {==}

def gcons(+g: List<&2, Nat>, +r: Btc.Got<List<&2, List<&2, Nat>>>) -> Btc.Got<List<&2, List<&2, Nat>>>:
  Addr.group.cons(g, r)

# A stream of n-bit groups, then fewer than n bits, cuts back into those groups.
def groups_stream(+n: Nat, +ds: List<&2, Nat>, +rest: List<&2, Nat>, +f: Nat, +hr: MNat.lt(Btc.len(rest), n), +hf: MNat.le(Btc.len(ds), f)) ->
  {Addr.groups(n, f, Btc.cat(Addr.stream(n, ds), rest)) == Btc.Got{bmap(n, ds), rest} : Btc.Got<List<&2, List<&2, Nat>>>}:
  match ds f:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+g:
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(n, rest), None{}, rbytes_short(n, rest, hr)) :
        {Addr.group.of(_, rest, +r => Addr.groups(n, g, r)) == Btc.Got{Nil{}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      {==}
    case Con{+d, +t} 0n:
      Empty.absurd({Addr.groups(n, 0n, Btc.cat(Addr.stream(n, Con{d, t}), rest)) == Btc.Got{bmap(n, Con{d, t}), rest} : Btc.Got<List<&2, List<&2, Nat>>>}, no(hf))
    case Con{+d, +t} 1n+g:
      +B = Addr.bits(n, d)
      +R = Btc.cat(Addr.stream(n, t), rest)
      %ssoc(B, Addr.stream(n, t), rest) :
        {Addr.groups(n, 1n+g, _) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      %bits_len(n, d) : {Addr.group.of(Btc.rbytes(_, Btc.cat(B, R)), Btc.cat(B, R), +r => Addr.groups(n, g, r)) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(Btc.len(B), Btc.cat(B, R)), G(List<&2, Nat>, B, R), rt_bytes(B, R)) :
        {Addr.group.of(_, Btc.cat(B, R), +r => Addr.groups(n, g, r)) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      %Equal.sym(Btc.Got<List<&2, List<&2, Nat>>>, Addr.groups(n, g, R), Btc.Got{bmap(n, t), rest}, groups_stream(n, t, rest, g, hr, MNat.le_of_succ_le_succ(Btc.len(t), g, hf))) :
        {Addr.group.cons(B, _) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      {==}

def GSpec(+n: Nat, +bs: List<&2, Nat>, g: Btc.Got<List<&2, List<&2, Nat>>>) -> Data:
  match g:
    case Btc.Got{+gs, +r}:
      Laws.Both({Btc.cat(conc(gs), r) == bs : List<&2, Nat>}, Laws.Both(AllLen(n, gs), MNat.lt(Btc.len(r), n)))

def le_rw(+a: Nat, +b: Nat, +c: Nat, +e: {a == b : Nat}, +h: MNat.le(a, c)) -> MNat.le(b, c):
  %e : MNat.le(_, c)
  h

def len_bound(+bs: List<&2, Nat>, +x: List<&2, Nat>, +r: List<&2, Nat>, +m: Nat, +g: Nat, +eb: {bs == Btc.cat(x, r) : List<&2, Nat>}, +el: {Btc.len(x) == 1n+m : Nat},
  +hf: MNat.le(Btc.len(bs), 1n+g)) -> MNat.le(Btc.len(r), g):
  +h1 = le_rw(Btc.len(bs), Btc.len(Btc.cat(x, r)), 1n+g, Equal.cong(List<&2, Nat>, Nat, z => Btc.len(z), bs, Btc.cat(x, r), eb), hf)
  +h2 = le_rw(Btc.len(Btc.cat(x, r)), Nat.add(Btc.len(x), Btc.len(r)), 1n+g, MList.length_append(&2, Nat, x, r), h1)
  +h3 = le_rw(Nat.add(Btc.len(x), Btc.len(r)), Nat.add(1n+m, Btc.len(r)), 1n+g, Equal.cong(Nat, Nat, z => Nat.add(z, Btc.len(r)), Btc.len(x), 1n+m, el), h2)
  MNat.le_trans(Btc.len(r), Nat.add(m, Btc.len(r)), g, MNat.le_add_left(Btc.len(r), m), MNat.le_of_succ_le_succ(Nat.add(m, Btc.len(r)), g, h3))

def gs.cons(+m: Nat, +x: List<&2, Nat>, +r: List<&2, Nat>, +bs: List<&2, Nat>, +gr: Btc.Got<List<&2, List<&2, Nat>>>, +ih: GSpec(1n+m, r, gr),
  +sp: Laws.Both({bs == Btc.cat(x, r) : List<&2, Nat>}, {Btc.len(x) == 1n+m : Nat})) -> GSpec(1n+m, bs, Addr.group.cons(x, gr)):
  match gr:
    case Btc.Got{+gs, +rr}:
      (+ec, +rest) = ih
      (+al, +lr) = rest
      (+eb, +el) = sp
      +e1 = Equal.trans(List<&2, Nat>, Btc.cat(Btc.cat(x, conc(gs)), rr), Btc.cat(x, Btc.cat(conc(gs), rr)), bs,
        Equal.sym(List<&2, Nat>, Btc.cat(x, Btc.cat(conc(gs), rr)), Btc.cat(Btc.cat(x, conc(gs)), rr), ssoc(x, conc(gs), rr)),
        Equal.trans(List<&2, Nat>, Btc.cat(x, Btc.cat(conc(gs), rr)), Btc.cat(x, r), bs,
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(x, z), Btc.cat(conc(gs), rr), r, ec), Equal.sym(List<&2, Nat>, bs, Btc.cat(x, r), eb)))
      (e1, ((el, al), lr))

def gs.of(+m: Nat, +g: Nat, +mm: Maybe<&2, Btc.Got<List<&2, Nat>>>, +bs: List<&2, Nat>, +em: {Btc.rbytes(1n+m, bs) == mm : Maybe<&2, Btc.Got<List<&2, Nat>>>}, +hf: MNat.le(Btc.len(bs), 1n+g),
  ih: @r:List<&2, Nat> -> MNat.le(Btc.len(r), g) -> GSpec(1n+m, r, Addr.groups(1n+m, g, r))) ->
  GSpec(1n+m, bs, Addr.group.of(mm, bs, +r => Addr.groups(1n+m, g, r))):
  match mm:
    case None{}:
      ({==}, (Unit{}, rbytes_none(1n+m, bs, em)))
    case Some{Btc.Got{+x, +r}}:
      +sp = rb_split(1n+m, bs, x, r, em)
      gs.cons(m, x, r, bs, Addr.groups(1n+m, g, r),
        ih(r, len_bound(bs, x, r, m, g, both_l({bs == Btc.cat(x, r) : List<&2, Nat>}, {Btc.len(x) == 1n+m : Nat}, sp), both_r({bs == Btc.cat(x, r) : List<&2, Nat>}, {Btc.len(x) == 1n+m : Nat}, sp), hf)), sp)

# With fuel at least the input length, the groups cover the input and leave fewer than n bits.
def groups_spec(+m: Nat, +f: Nat, +bs: List<&2, Nat>, +hf: MNat.le(Btc.len(bs), f)) -> GSpec(1n+m, bs, Addr.groups(1n+m, f, bs)):
  match f bs:
    case 0n Nil{}:
      ({==}, (Unit{}, {==}))
    case 0n Con{+x, +t}:
      Empty.absurd(GSpec(1n+m, Con{x, t}, Addr.groups(1n+m, 0n, Con{x, t})), no(hf))
    case 1n+g _:
      gs.of(m, g, Btc.rbytes(1n+m, bs), bs, {==}, hf, +r => +h => groups_spec(m, g, r, h))

def bits_app_l(+a: List<&2, Nat>, +b: List<&2, Nat>, +h: Bits(Btc.cat(a, b))) -> Bits(a):
  match a:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (+h0, +ht) = h
      (h0, bits_app_l(t, b, ht))

def bits_app_r(+a: List<&2, Nat>, +b: List<&2, Nat>, +h: Bits(Btc.cat(a, b))) -> Bits(b):
  match a:
    case Nil{}:
      h
    case Con{+x, +t}:
      (+h0, +ht) = h
      bits_app_r(t, b, ht)

def bits_cat(+a: List<&2, Nat>, +b: List<&2, Nat>, +ha: Bits(a), +hb: Bits(b)) -> Bits(Btc.cat(a, b)):
  match a:
    case Nil{}:
      hb
    case Con{+x, +t}:
      (+h0, +ht) = ha
      (h0, bits_cat(t, b, ht, hb))

def bits_zeros(+k: Nat) -> Bits(Addr.zeros(k)):
  match k:
    case 0n:
      Unit{}
    case 1n+j:
      ({==}, bits_zeros(j))

def bits_conc(+gs: List<&2, List<&2, Nat>>, +h: Bits(conc(gs))) -> AllBits(gs):
  match gs:
    case Nil{}:
      Unit{}
    case Con{+g, +t}:
      (bits_app_l(g, conc(t), h), bits_conc(t, bits_app_r(g, conc(t), h)))

def div_lt2(+x: Nat, +q: Nat, +h: MNat.lt(x, Nat.add(1n+q, 1n+q))) -> MNat.lt(Nat.div(x, 1n+q), 2n):
  MNat.lt_of_not_le(2n, Nat.div(x, 1n+q),
    Equal.trans(Bool, Nat.is_le(2n, Nat.div(x, 1n+q)), Nat.is_le(Nat.add(1n+q, 1n+q), x), False{},
      Equal.trans(Bool, Nat.is_le(2n, Nat.div(x, 1n+q)), Nat.is_le(Nat.mul(2n, 1n+q), x), Nat.is_le(Nat.add(1n+q, 1n+q), x),
        MNat.le_div_iff_mul_le(2n, x, q),
        Equal.cong(Nat, Bool, z => Nat.is_le(Nat.add(1n+q, z), x), Nat.add(1n+q, 0n), 1n+q, MNat.add_zero(1n+q))),
      MNat.not_le_of_lt(x, Nat.add(1n+q, 1n+q), h)))

def bits_of(+w: Nat, +x: Nat, +h: MNat.lt(x, Addr.pow2(w))) -> Bits(Addr.bits(w, x)):
  match w:
    case 0n:
      Unit{}
    case 1n+k:
      (div_lt2(x, Addr.pm(k), h), bits_of(k, Nat.mod(x, Addr.pow2(k)), MNat.mod_lt(x, Addr.pm(k))))

def Below(+n: Nat, xs: List<&2, Nat>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, t}:
      Laws.Both(MNat.lt(x, n), Below(n, t))

def octets_below(+xs: List<&2, Nat>, +o: Laws.Octets(xs)) -> Below(256n, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (+h0, +ht) = o
      (h0, octets_below(t, ht))

def below_true(+n: Nat, +xs: List<&2, Nat>, +e: {Addr.below(n, xs) == True{} : Bool}) -> Below(n, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      +a = and_true(Nat.is_lt(x, n), Addr.below(n, t), e)
      (both_l({Nat.is_lt(x, n) == True{} : Bool}, {Addr.below(n, t) == True{} : Bool}, a), below_true(n, t, both_r({Nat.is_lt(x, n) == True{} : Bool}, {Addr.below(n, t) == True{} : Bool}, a)))

def bits_stream(+w: Nat, +xs: List<&2, Nat>, +h: Below(Addr.pow2(w), xs)) -> Bits(Addr.stream(w, xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (+h0, +ht) = h
      bits_cat(Addr.bits(w, x), Addr.stream(w, t), bits_of(w, x, h0), bits_stream(w, t, ht))

def values_stream(+w: Nat, +gs: List<&2, List<&2, Nat>>, +al: AllLen(w, gs), +ab: AllBits(gs)) -> {Addr.stream(w, Addr.values(gs)) == conc(gs) : List<&2, Nat>}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      (+el, +alt) = al
      (+bg, +abt) = ab
      %el : {Btc.cat(Addr.bits(_, Addr.value(g)), Addr.stream(w, Addr.values(t))) == Btc.cat(g, conc(t)) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, Addr.bits(Btc.len(g), Addr.value(g)), g, bits_val(g, bg)) : {Btc.cat(_, Addr.stream(w, Addr.values(t))) == Btc.cat(g, conc(t)) : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, Addr.stream(w, Addr.values(t)), conc(t), values_stream(w, t, alt, abt)) : {Btc.cat(g, _) == Btc.cat(g, conc(t)) : List<&2, Nat>}
      {==}

def values_bits(+w: Nat, +ds: List<&2, Nat>, +h: Below(Addr.pow2(w), ds)) -> {Addr.values(bmap(w, ds)) == ds : List<&2, Nat>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      (+h0, +ht) = h
      %Equal.sym(Nat, Addr.value(Addr.bits(w, d)), d, val_bits(w, d, h0)) : {Con{_, Addr.values(bmap(w, t))} == Con{d, t} : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, Addr.values(bmap(w, t)), t, values_bits(w, t, ht)) : {Con{d, _} == Con{d, t} : List<&2, Nat>}
      {==}

def len_zeros(+k: Nat) -> {Btc.len(Addr.zeros(k)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      %Equal.sym(Nat, Btc.len(Addr.zeros(j)), j, len_zeros(j)) : {1n+_ == 1n+j : Nat}
      {==}

def is_zero_zeros(+k: Nat) -> {Addr.is_zero(Addr.zeros(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      is_zero_zeros(j)

def zero_eq(+t: List<&2, Nat>, +e: {Addr.is_zero(t) == True{} : Bool}) -> {t == Addr.zeros(Btc.len(t)) : List<&2, Nat>}:
  match t:
    case Nil{}:
      {==}
    case Con{+b, +u}:
      +a = and_true(Nat.is_eq(b, 0n), Addr.is_zero(u), e)
      %MNat.eq_of_is_eq(b, 0n, both_l({Nat.is_eq(b, 0n) == True{} : Bool}, {Addr.is_zero(u) == True{} : Bool}, a)) : {Con{b, u} == Con{_, Addr.zeros(Btc.len(u))} : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, u, Addr.zeros(Btc.len(u)), zero_eq(u, both_r({Nat.is_eq(b, 0n) == True{} : Bool}, {Addr.is_zero(u) == True{} : Bool}, a))) : {Con{b, _} == Con{b, Addr.zeros(Btc.len(u))} : List<&2, Nat>}
      {==}

def zeros_split(+t: Nat, +k: Nat, +h: MNat.le(t, k)) -> {Addr.zeros(k) == Btc.cat(Addr.zeros(t), Addr.zeros(Nat.sub(k, t))) : List<&2, Nat>}:
  match t k:
    case 0n 0n:
      {==}
    case 0n 1n+b:
      {==}
    case 1n+a 0n:
      Empty.absurd({Addr.zeros(0n) == Btc.cat(Addr.zeros(1n+a), Addr.zeros(Nat.sub(0n, 1n+a))) : List<&2, Nat>}, no(h))
    case 1n+a 1n+b:
      %Equal.sym(List<&2, Nat>, Addr.zeros(b), Btc.cat(Addr.zeros(a), Addr.zeros(Nat.sub(b, a))), zeros_split(a, b, MNat.le_of_succ_le_succ(a, b, h))) : {Con{0n, _} == Con{0n, Btc.cat(Addr.zeros(a), Addr.zeros(Nat.sub(b, a)))} : List<&2, Nat>}
      {==}

def head0(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{+x, +t}:
      x

def zeros_len(+r: List<&2, Nat>, +k: Nat, +e: {r == Addr.zeros(k) : List<&2, Nat>}) -> {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>}:
  %Equal.sym(List<&2, Nat>, r, Addr.zeros(k), e) : {_ == Addr.zeros(Btc.len(_)) : List<&2, Nat>}
  %Equal.sym(Nat, Btc.len(Addr.zeros(k)), k, len_zeros(k)) : {Addr.zeros(k) == Addr.zeros(_) : List<&2, Nat>}
  {==}

# Two lists that append to zeros are zeros.
def zeros_parts(+m: List<&2, Nat>, +r: List<&2, Nat>, +k: Nat, +e: {Btc.cat(m, r) == Addr.zeros(k) : List<&2, Nat>}) ->
  Laws.Both({m == Addr.zeros(Btc.len(m)) : List<&2, Nat>}, {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>}):
  match m k:
    case Nil{} _:
      ({==}, zeros_len(r, k, e))
    case Con{+a, +t} 0n:
      Empty.absurd(Laws.Both({Con{a, t} == Addr.zeros(Btc.len(Con{a, t})) : List<&2, Nat>}, {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>}),
        no2(Equal.cong(List<&2, Nat>, Bool, z => nonempty(Nat, z), Con{a, Btc.cat(t, r)}, Nil{}, e)))
    case Con{+a, +t} 1n+j:
      +ea = Equal.cong(List<&2, Nat>, Nat, z => head0(z), Con{a, Btc.cat(t, r)}, Con{0n, Addr.zeros(j)}, e)
      +et = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => tail_of(Nat, z), Con{a, Btc.cat(t, r)}, Con{0n, Addr.zeros(j)}, e)
      +ih = zeros_parts(t, r, j, et)
      %Equal.sym(Nat, a, 0n, ea) : Laws.Both({Con{_, t} == Addr.zeros(Btc.len(Con{a, t})) : List<&2, Nat>}, {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>})
      %Equal.sym(List<&2, Nat>, t, Addr.zeros(Btc.len(t)), both_l({t == Addr.zeros(Btc.len(t)) : List<&2, Nat>}, {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>}, ih)) :
        Laws.Both({Con{0n, _} == Addr.zeros(Btc.len(Con{a, t})) : List<&2, Nat>}, {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>})
      ({==}, both_r({t == Addr.zeros(Btc.len(t)) : List<&2, Nat>}, {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>}, ih))

def le_rw_r(+a: Nat, +b: Nat, +c: Nat, +e: {b == c : Nat}, +h: MNat.le(a, b)) -> MNat.le(a, c):
  %e : MNat.le(a, _)
  h

# When a ++ r == c ++ d and r is no longer than d, a is c and then a piece m with m ++ r == d.
def app_split(+a: List<&2, Nat>, +r: List<&2, Nat>, +c: List<&2, Nat>, +d: List<&2, Nat>, +e: {Btc.cat(a, r) == Btc.cat(c, d) : List<&2, Nat>}, +h: MNat.le(Btc.len(r), Btc.len(d))) ->
  Laws.Both({a == Btc.cat(c, List.drop(&2, Nat, a, Btc.len(c))) : List<&2, Nat>}, {Btc.cat(List.drop(&2, Nat, a, Btc.len(c)), r) == d : List<&2, Nat>}):
  +la = Btc.len(a)
  +lr = Btc.len(r)
  +lc = Btc.len(c)
  +ld = Btc.len(d)
  +el = Equal.trans(Nat, Nat.add(la, lr), Btc.len(Btc.cat(a, r)), Nat.add(lc, ld), Equal.sym(Nat, Btc.len(Btc.cat(a, r)), Nat.add(la, lr), MList.length_append(&2, Nat, a, r)),
    Equal.trans(Nat, Btc.len(Btc.cat(a, r)), Btc.len(Btc.cat(c, d)), Nat.add(lc, ld), Equal.cong(List<&2, Nat>, Nat, z => Btc.len(z), Btc.cat(a, r), Btc.cat(c, d), e), MList.length_append(&2, Nat, c, d)))
  +h1 = le_rw(Nat.add(la, lr), Nat.add(lc, ld), Nat.add(la, ld), el, MNat.add_le_add_left(lr, ld, la, h))
  +hca = Equal.trans(Bool, Nat.is_le(lc, la), Nat.is_le(Nat.add(lc, ld), Nat.add(la, ld)), True{}, MNat.add_le_add_iff_right(lc, la, ld), h1)
  +et = Equal.trans(List<&2, Nat>, List.take(&2, Nat, a, lc), List.take(&2, Nat, Btc.cat(a, r), lc), c,
    Equal.sym(List<&2, Nat>, List.take(&2, Nat, Btc.cat(a, r), lc), List.take(&2, Nat, a, lc), MList.take_append_of_le_length(&2, Nat, a, r, lc, hca)),
    Equal.trans(List<&2, Nat>, List.take(&2, Nat, Btc.cat(a, r), lc), List.take(&2, Nat, Btc.cat(c, d), lc), c,
      Equal.cong(List<&2, Nat>, List<&2, Nat>, z => List.take(&2, Nat, z, lc), Btc.cat(a, r), Btc.cat(c, d), e),
      Equal.trans(List<&2, Nat>, List.take(&2, Nat, Btc.cat(c, d), lc), List.take(&2, Nat, c, lc), c, MList.take_append_of_le_length(&2, Nat, c, d, lc, MNat.le_refl(lc)), MList.take_length(Nat, c))))
  +m = List.drop(&2, Nat, a, lc)
  +eA = Equal.trans(List<&2, Nat>, a, Btc.cat(List.take(&2, Nat, a, lc), m), Btc.cat(c, m), Equal.sym(List<&2, Nat>, Btc.cat(List.take(&2, Nat, a, lc), m), a, MList.take_append_drop(&2, Nat, a, lc)),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, m), List.take(&2, Nat, a, lc), c, et))
  +eB = app_cancel(Nat, c, Btc.cat(m, r), d,
    Equal.trans(List<&2, Nat>, Btc.cat(c, Btc.cat(m, r)), Btc.cat(Btc.cat(c, m), r), Btc.cat(c, d), ssoc(c, m, r),
      Equal.trans(List<&2, Nat>, Btc.cat(Btc.cat(c, m), r), Btc.cat(a, r), Btc.cat(c, d),
        Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, r), Btc.cat(c, m), a, Equal.sym(List<&2, Nat>, a, Btc.cat(c, m), eA)), e)))
  (eA, eB)

def lt_rw_r(+a: Nat, +b: Nat, +c: Nat, +e: {b == c : Nat}, +h: MNat.lt(a, b)) -> MNat.lt(a, c):
  %e : MNat.lt(a, _)
  h

def bits_rw(+a: List<&2, Nat>, +b: List<&2, Nat>, +e: {a == b : List<&2, Nat>}, +h: Bits(b)) -> Bits(a):
  %Equal.sym(List<&2, Nat>, a, b, e) : Bits(_)
  h

def len_stream_ge(+m: Nat, +xs: List<&2, Nat>) -> MNat.le(Btc.len(xs), Btc.len(Addr.stream(1n+m, xs))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +S = Addr.stream(1n+m, t)
      +h = MNat.succ_le_succ(Btc.len(t), Nat.add(m, Btc.len(S)), MNat.le_trans(Btc.len(t), Btc.len(S), Nat.add(m, Btc.len(S)), len_stream_ge(m, t), MNat.le_add_left(Btc.len(S), m)))
      +h2 = le_rw_r(1n+Btc.len(t), Nat.add(1n+m, Btc.len(S)), Nat.add(Btc.len(Addr.bits(1n+m, x)), Btc.len(S)),
        Equal.cong(Nat, Nat, z => Nat.add(z, Btc.len(S)), 1n+m, Btc.len(Addr.bits(1n+m, x)), Equal.sym(Nat, Btc.len(Addr.bits(1n+m, x)), 1n+m, bits_len(1n+m, x))), h)
      le_rw_r(1n+Btc.len(t), Nat.add(Btc.len(Addr.bits(1n+m, x)), Btc.len(S)), Btc.len(Btc.cat(Addr.bits(1n+m, x), S)),
        Equal.sym(Nat, Btc.len(Btc.cat(Addr.bits(1n+m, x), S)), Nat.add(Btc.len(Addr.bits(1n+m, x)), Btc.len(S)), MList.length_append(&2, Nat, Addr.bits(1n+m, x), S)), h2)

def below_vals(+gs: List<&2, List<&2, Nat>>, +al: AllLen(5n, gs), +ab: AllBits(gs)) -> {Addr.below(32n, Addr.values(gs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      (+el, +alt) = al
      (+bg, +abt) = ab
      +hv = lt_rw_r(Addr.value(g), Addr.pow2(Btc.len(g)), Addr.pow2(5n), Equal.cong(Nat, Nat, z => Addr.pow2(z), Btc.len(g), 5n, el), val_lt(g, bg))
      %Equal.sym(Bool, Nat.is_lt(Addr.value(g), 32n), True{}, hv) : {Bool.and(_, Addr.below(32n, Addr.values(t))) == True{} : Bool}
      below_vals(t, alt, abt)

def lt_rw(+a: Nat, +b: Nat, +c: Nat, +e: {a == b : Nat}, +h: MNat.lt(a, c)) -> MNat.lt(b, c):
  %e : MNat.lt(_, c)
  h

def cr.g(+gr: Btc.Got<List<&2, List<&2, Nat>>>, +xs: List<&2, Nat>, +o: Laws.Octets(xs), +sp: GSpec(5n, Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n)), gr)) ->
  {Addr.from5(Addr.values(Addr.got.val(gr))) == Some{xs} : Maybe<&2, List<&2, Nat>>}:
  match gr:
    case Btc.Got{+gs, +r}:
      (+eG, +rest) = sp
      (+al, +lr) = rest
      +bS = bits_cat(Addr.stream(8n, xs), Addr.zeros(4n), bits_stream(8n, xs, octets_below(xs, o)), bits_zeros(4n))
      +bG = bits_conc(gs, bits_app_l(conc(gs), r, bits_rw(Btc.cat(conc(gs), r), Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n)), eG, bS)))
      +vs = values_stream(5n, gs, al, bG)
      +sp2 = app_split(conc(gs), r, Addr.stream(8n, xs), Addr.zeros(4n), eG, MNat.le_of_lt_succ(Btc.len(r), 4n, lr))
      +m = List.drop(&2, Nat, conc(gs), Btc.len(Addr.stream(8n, xs)))
      +eM = both_l({conc(gs) == Btc.cat(Addr.stream(8n, xs), m) : List<&2, Nat>}, {Btc.cat(m, r) == Addr.zeros(4n) : List<&2, Nat>}, sp2)
      +eB = both_r({conc(gs) == Btc.cat(Addr.stream(8n, xs), m) : List<&2, Nat>}, {Btc.cat(m, r) == Addr.zeros(4n) : List<&2, Nat>}, sp2)
      +eMz = both_l({m == Addr.zeros(Btc.len(m)) : List<&2, Nat>}, {r == Addr.zeros(Btc.len(r)) : List<&2, Nat>}, zeros_parts(m, r, 4n, eB))
      +q = Btc.len(m)
      +hq = le_rw_r(q, Btc.len(Btc.cat(m, r)), 4n, Equal.cong(List<&2, Nat>, Nat, z => Btc.len(z), Btc.cat(m, r), Addr.zeros(4n), eB), len_app_l(m, r))
      +Y = Btc.cat(Addr.stream(8n, xs), Addr.zeros(q))
      +hl = lt_rw(q, Btc.len(Addr.zeros(q)), 8n, Equal.sym(Nat, Btc.len(Addr.zeros(q)), q, len_zeros(q)), MNat.lt_of_le_of_lt(q, 4n, 8n, hq, {==}))
      +hf = MNat.le_trans(Btc.len(xs), Btc.len(Addr.stream(8n, xs)), Btc.len(Y), len_stream_ge(7n, xs), len_app_l(Addr.stream(8n, xs), Addr.zeros(q)))
      +gsx = groups_stream(8n, xs, Addr.zeros(q), Btc.len(Y), hl, hf)
      %Equal.sym(Bool, Addr.below(32n, Addr.values(gs)), True{}, below_vals(gs, al, bG)) : {Addr.from5.ok(_, Addr.stream(5n, Addr.values(gs))) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, Nat>, Addr.stream(5n, Addr.values(gs)), conc(gs), vs) : {Addr.from5.ok(True{}, _) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, Nat>, conc(gs), Btc.cat(Addr.stream(8n, xs), m), eM) : {Addr.from5.ok(True{}, _) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, Nat>, m, Addr.zeros(q), eMz) : {Addr.from5.ok(True{}, Btc.cat(Addr.stream(8n, xs), _)) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(Btc.Got<List<&2, List<&2, Nat>>>, Addr.groups(8n, Btc.len(Y), Y), Btc.Got{bmap(8n, xs), Addr.zeros(q)}, gsx) : {Addr.from5.rest(_) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(Nat, Btc.len(Addr.zeros(q)), q, len_zeros(q)) : {Bool.pick(Maybe<&2, List<&2, Nat>>, Bool.and(Nat.is_lt(_, 5n), Addr.is_zero(Addr.zeros(q))), Some{Addr.values(bmap(8n, xs))}, None{}) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(Bool, Nat.is_lt(q, 5n), True{}, MNat.lt_of_le_of_lt(q, 4n, 5n, hq, {==})) : {Bool.pick(Maybe<&2, List<&2, Nat>>, Bool.and(_, Addr.is_zero(Addr.zeros(q))), Some{Addr.values(bmap(8n, xs))}, None{}) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(Bool, Addr.is_zero(Addr.zeros(q)), True{}, is_zero_zeros(q)) : {Bool.pick(Maybe<&2, List<&2, Nat>>, Bool.and(True{}, _), Some{Addr.values(bmap(8n, xs))}, None{}) == Some{xs} : Maybe<&2, List<&2, Nat>>}
      %Equal.sym(List<&2, Nat>, Addr.values(bmap(8n, xs)), xs, values_bits(8n, xs, octets_below(xs, o))) : {Some{_} == Some{xs} : Maybe<&2, List<&2, Nat>>}
      {==}

def Laws.convert_roundtrip(xs, oct):
  cr.g(Addr.groups(5n, Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), xs, oct,
    groups_spec(4n, Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n)), MNat.le_refl(Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))))))

def cc.k(c2: Bool, +hs: List<&2, List<&2, Nat>>, +tt: List<&2, Nat>, +ds: List<&2, Nat>, +xs: List<&2, Nat>, +bl: Below(32n, ds), +eH: {Btc.cat(conc(hs), tt) == Addr.stream(5n, ds) : List<&2, Nat>}, +alH: AllLen(8n, hs),
  +ec2: {Bool.and(Nat.is_lt(Btc.len(tt), 5n), Addr.is_zero(tt)) == c2 : Bool}, +h: {Bool.pick(Maybe<&2, List<&2, Nat>>, c2, Some{Addr.values(hs)}, None{}) == Some{xs} : Maybe<&2, List<&2, Nat>>}) ->
  {Addr.to5(xs) == ds : List<&2, Nat>}:
  match c2:
    case False{}:
      Empty.absurd({Addr.to5(xs) == ds : List<&2, Nat>}, none_some(List<&2, Nat>, xs, h))
    case True{}:
      +evh = some_inj(List<&2, Nat>, Addr.values(hs), Addr.values(hs), xs, h)
      +a = and_true(Nat.is_lt(Btc.len(tt), 5n), Addr.is_zero(tt), ec2)
      +elt = both_l({Nat.is_lt(Btc.len(tt), 5n) == True{} : Bool}, {Addr.is_zero(tt) == True{} : Bool}, a)
      +eT = zero_eq(tt, both_r({Nat.is_lt(Btc.len(tt), 5n) == True{} : Bool}, {Addr.is_zero(tt) == True{} : Bool}, a))
      +t = Btc.len(tt)
      +ht = MNat.le_of_lt_succ(t, 4n, elt)
      +bH = bits_conc(hs, bits_app_l(conc(hs), tt, bits_rw(Btc.cat(conc(hs), tt), Addr.stream(5n, ds), eH, bits_stream(5n, ds, bl))))
      +vsH = values_stream(8n, hs, alH, bH)
      +z4 = Addr.zeros(Nat.sub(4n, t))
      +e1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, Addr.zeros(4n)), Addr.stream(8n, Addr.values(hs)), conc(hs), vsH)
      +e2 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(conc(hs), z), Addr.zeros(4n), Btc.cat(Addr.zeros(t), z4), zeros_split(t, 4n, ht))
      +e3 = ssoc(conc(hs), Addr.zeros(t), z4)
      +e4 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(Btc.cat(conc(hs), z), z4), Addr.zeros(t), tt, Equal.sym(List<&2, Nat>, tt, Addr.zeros(t), eT))
      +e5 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, z4), Btc.cat(conc(hs), tt), Addr.stream(5n, ds), eH)
      +eX = Equal.trans(List<&2, Nat>, Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n)), Btc.cat(conc(hs), Addr.zeros(4n)), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t))), e1,
        Equal.trans(List<&2, Nat>, Btc.cat(conc(hs), Addr.zeros(4n)), Btc.cat(conc(hs), Btc.cat(Addr.zeros(t), z4)), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t))), e2,
          Equal.trans(List<&2, Nat>, Btc.cat(conc(hs), Btc.cat(Addr.zeros(t), z4)), Btc.cat(Btc.cat(conc(hs), Addr.zeros(t)), z4), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t))), e3,
            Equal.trans(List<&2, Nat>, Btc.cat(Btc.cat(conc(hs), Addr.zeros(t)), z4), Btc.cat(Btc.cat(conc(hs), tt), z4), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t))), e4, e5))))
      +hl = lt_rw(Nat.sub(4n, t), Btc.len(z4), 5n, Equal.sym(Nat, Btc.len(z4), Nat.sub(4n, t), len_zeros(Nat.sub(4n, t))), MNat.lt_succ_of_le(Nat.sub(4n, t), 4n, MNat.sub_le(4n, t)))
      +hf = le_rw_r(Btc.len(ds), Btc.len(Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t)))), Btc.len(Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n))), Equal.cong(List<&2, Nat>, Nat, z => Btc.len(z), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t))), Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n)), Equal.sym(List<&2, Nat>, Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n)), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t))), eX)),
        MNat.le_trans(Btc.len(ds), Btc.len(Addr.stream(5n, ds)), Btc.len(Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t)))), len_stream_ge(4n, ds), len_app_l(Addr.stream(5n, ds), z4)))
      +gsy = groups_stream(5n, ds, z4, Btc.len(Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n))), hl, hf)
      %evh : {Addr.to5(_) == ds : List<&2, Nat>}
      %Equal.sym(List<&2, Nat>, Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n)), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t))), eX) : {Addr.values(Addr.got.val(Addr.groups(5n, Btc.len(Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n))), _))) == ds : List<&2, Nat>}
      %Equal.sym(Btc.Got<List<&2, List<&2, Nat>>>, Addr.groups(5n, Btc.len(Btc.cat(Addr.stream(8n, Addr.values(hs)), Addr.zeros(4n))), Btc.cat(Addr.stream(5n, ds), Addr.zeros(Nat.sub(4n, t)))), Btc.Got{bmap(5n, ds), z4}, gsy) : {Addr.values(Addr.got.val(_)) == ds : List<&2, Nat>}
      values_bits(5n, ds, bl)

def cc.g(+gr: Btc.Got<List<&2, List<&2, Nat>>>, +ds: List<&2, Nat>, +xs: List<&2, Nat>, +bl: Below(32n, ds), +sp8: GSpec(8n, Addr.stream(5n, ds), gr), +h: {Addr.from5.rest(gr) == Some{xs} : Maybe<&2, List<&2, Nat>>}) ->
  {Addr.to5(xs) == ds : List<&2, Nat>}:
  match gr:
    case Btc.Got{+hs, +tt}:
      (+eH, +rest) = sp8
      (+alH, +lrH) = rest
      cc.k(Bool.and(Nat.is_lt(Btc.len(tt), 5n), Addr.is_zero(tt)), hs, tt, ds, xs, bl, eH, alH, {==}, h)

def cc.c(c: Bool, +ds: List<&2, Nat>, +xs: List<&2, Nat>, +ec: {Addr.below(32n, ds) == c : Bool}, +h: {Addr.from5.ok(c, Addr.stream(5n, ds)) == Some{xs} : Maybe<&2, List<&2, Nat>>}) ->
  {Addr.to5(xs) == ds : List<&2, Nat>}:
  match c:
    case False{}:
      Empty.absurd({Addr.to5(xs) == ds : List<&2, Nat>}, none_some(List<&2, Nat>, xs, h))
    case True{}:
      cc.g(Addr.groups(8n, Btc.len(Addr.stream(5n, ds)), Addr.stream(5n, ds)), ds, xs, below_true(32n, ds, ec), groups_spec(7n, Btc.len(Addr.stream(5n, ds)), Addr.stream(5n, ds), MNat.le_refl(Btc.len(Addr.stream(5n, ds)))), h)

def Laws.convert_canonical(ds, xs, h):
  cc.c(Addr.below(32n, ds), ds, xs, {==}, h)

def fives_of(+xs: List<&2, Nat>, +h: Below(32n, xs)) -> B32L.Fives(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (+h0, +ht) = h
      (h0, fives_of(t, ht))

def len_values(+gs: List<&2, List<&2, Nat>>) -> {Btc.len(Addr.values(gs)) == Btc.count(List<&2, Nat>, gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      %Equal.sym(Nat, Btc.len(Addr.values(t)), Btc.count(List<&2, Nat>, t), len_values(t)) : {1n+_ == 1n+Btc.count(List<&2, Nat>, t) : Nat}
      {==}

def len_conc(+gs: List<&2, List<&2, Nat>>, +al: AllLen(5n, gs)) -> {Btc.len(conc(gs)) == Nat.mul(Btc.count(List<&2, Nat>, gs), 5n) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      (+el, +alt) = al
      %MList.length_append_sym(&2, Nat, g, conc(t)) : {_ == Nat.mul(1n+Btc.count(List<&2, Nat>, t), 5n) : Nat}
      %Equal.sym(Nat, Btc.len(g), 5n, el) : {Nat.add(_, Btc.len(conc(t))) == Nat.mul(1n+Btc.count(List<&2, Nat>, t), 5n) : Nat}
      %Equal.sym(Nat, Btc.len(conc(t)), Nat.mul(Btc.count(List<&2, Nat>, t), 5n), len_conc(t, alt)) : {Nat.add(5n, _) == Nat.mul(1n+Btc.count(List<&2, Nat>, t), 5n) : Nat}
      {==}

def len_stream8(+xs: List<&2, Nat>) -> {Btc.len(Addr.stream(8n, xs)) == Nat.mul(Btc.len(xs), 8n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %MList.length_append_sym(&2, Nat, Addr.bits(8n, x), Addr.stream(8n, t)) : {_ == Nat.mul(1n+Btc.len(t), 8n) : Nat}
      %Equal.sym(Nat, Btc.len(Addr.bits(8n, x)), 8n, bits_len(8n, x)) : {Nat.add(_, Btc.len(Addr.stream(8n, t))) == Nat.mul(1n+Btc.len(t), 8n) : Nat}
      %Equal.sym(Nat, Btc.len(Addr.stream(8n, t)), Nat.mul(Btc.len(t), 8n), len_stream8(t)) : {Nat.add(8n, _) == Nat.mul(1n+Btc.len(t), 8n) : Nat}
      {==}

def le64.k(c: Bool, +g: Nat, +ec: {Nat.is_le(65n, g) == c : Bool}, +h: MNat.le(Nat.mul(g, 5n), 324n)) -> MNat.le(g, 64n):
  match c:
    case True{}:
      Empty.absurd(MNat.le(g, 64n), no(MNat.le_trans(325n, Nat.mul(g, 5n), 324n, MNat.mul_le_mul_right(65n, g, 5n, ec), h)))
    case False{}:
      MNat.le_of_lt_succ(g, 64n, MNat.lt_of_not_le(65n, g, ec))

# The groups and bounds of to5 on octets: every value is below 32, and 40 octets make at most 64 groups.
def tb.g(+gr: Btc.Got<List<&2, List<&2, Nat>>>, +xs: List<&2, Nat>, +o: Laws.Octets(xs), +hl: MNat.le(Btc.len(xs), 40n), +sp: GSpec(5n, Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n)), gr)) ->
  Laws.Both({Addr.below(32n, Addr.values(Addr.got.val(gr))) == True{} : Bool}, MNat.le(Btc.len(Addr.values(Addr.got.val(gr))), 64n)):
  match gr:
    case Btc.Got{+gs, +r}:
      (+eG, +rest) = sp
      (+al, +lr) = rest
      +bS = bits_cat(Addr.stream(8n, xs), Addr.zeros(4n), bits_stream(8n, xs, octets_below(xs, o)), bits_zeros(4n))
      +bG = bits_conc(gs, bits_app_l(conc(gs), r, bits_rw(Btc.cat(conc(gs), r), Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n)), eG, bS)))
      +h1 = le_rw_r(Btc.len(conc(gs)), Btc.len(Btc.cat(conc(gs), r)), Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), Equal.cong(List<&2, Nat>, Nat, z => Btc.len(z), Btc.cat(conc(gs), r), Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n)), eG), len_app_l(conc(gs), r))
      +h2 = le_rw_r(Btc.len(conc(gs)), Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), Nat.add(Btc.len(Addr.stream(8n, xs)), 4n), MList.length_append(&2, Nat, Addr.stream(8n, xs), Addr.zeros(4n)), h1)
      +h3 = le_rw_r(Btc.len(conc(gs)), Nat.add(Btc.len(Addr.stream(8n, xs)), 4n), Nat.add(Nat.mul(Btc.len(xs), 8n), 4n),
        Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Btc.len(Addr.stream(8n, xs)), Nat.mul(Btc.len(xs), 8n), len_stream8(xs)), h2)
      +h4 = MNat.le_trans(Btc.len(conc(gs)), Nat.add(Nat.mul(Btc.len(xs), 8n), 4n), 324n, h3,
        MNat.add_le_add(Nat.mul(Btc.len(xs), 8n), 4n, 320n, 4n, MNat.mul_le_mul_right(Btc.len(xs), 40n, 8n, hl), {==}))
      +h5 = le_rw(Btc.len(conc(gs)), Nat.mul(Btc.count(List<&2, Nat>, gs), 5n), 324n, len_conc(gs, al), h4)
      +h6 = le64.k(Nat.is_le(65n, Btc.count(List<&2, Nat>, gs)), Btc.count(List<&2, Nat>, gs), {==}, h5)
      (below_vals(gs, al, bG), le_rw(Btc.count(List<&2, Nat>, gs), Btc.len(Addr.values(gs)), 64n, Equal.sym(Nat, Btc.len(Addr.values(gs)), Btc.count(List<&2, Nat>, gs), len_values(gs)), h6))

def to5_bounds(+xs: List<&2, Nat>, +o: Laws.Octets(xs), +hl: MNat.le(Btc.len(xs), 40n)) ->
  Laws.Both({Addr.below(32n, Addr.to5(xs)) == True{} : Bool}, MNat.le(Btc.len(Addr.to5(xs)), 64n)):
  tb.g(Addr.groups(5n, Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), xs, o, hl, groups_spec(4n, Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))), Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n)), MNat.le_refl(Btc.len(Btc.cat(Addr.stream(8n, xs), Addr.zeros(4n))))))

def vok.k(c: Bool, +ver: Nat, +ec: {Nat.is_eq(ver, 0n) == c : Bool}) -> {Addr.variant.ok(Bool.pick(B32.Variant, c, B32.Bech32{}, B32.Bech32m{}), ver) == True{} : Bool}:
  match c:
    case True{}:
      ec
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(ver, 0n), False{}, ec) : {Bool.not(_) == True{} : Bool}
      {==}

def hrp_len(+n: Addr.Network) -> MNat.le(B32.len(Addr.hrp(n)), 4n):
  match n:
    case Addr.Main{}:
      {==}
    case Addr.Test{}:
      {==}
    case Addr.Signet{}:
      {==}
    case Addr.Regtest{}:
      {==}

def hrp_valid(+n: Addr.Network) -> {B32.valid_hrp(Addr.hrp(n)) == True{} : Bool}:
  match n:
    case Addr.Main{}:
      {==}
    case Addr.Test{}:
      {==}
    case Addr.Signet{}:
      {==}
    case Addr.Regtest{}:
      {==}

def hrp_lower(+n: Addr.Network) -> {B32.any.upper(Addr.hrp(n)) == False{} : Bool}:
  match n:
    case Addr.Main{}:
      {==}
    case Addr.Test{}:
      {==}
    case Addr.Signet{}:
      {==}
    case Addr.Regtest{}:
      {==}

def sw.top(+n: Addr.Network, +n2: Addr.Network, +ver: Nat, +prog: List<&2, Nat>, +oct: Laws.Octets(prog), +ok: {Addr.witness.ok(ver, prog) == True{} : Bool}) ->
  {Addr.segwit.decode(n2, Addr.segwit.encode(n, ver, prog)) == Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Some{Addr.Witness{ver, prog}}, None{}) : Maybe<&2, Addr.Witness>}:
  +a1 = and_true(Nat.is_le(ver, 16n), Bool.and(Bool.and(Nat.is_le(2n, Btc.len(prog)), Nat.is_le(Btc.len(prog), 40n)), Bool.or(Bool.not(Nat.is_eq(ver, 0n)), Bool.or(Nat.is_eq(Btc.len(prog), 20n), Nat.is_eq(Btc.len(prog), 32n)))), ok)
  +hv = both_l({Nat.is_le(ver, 16n) == True{} : Bool}, {Bool.and(Bool.and(Nat.is_le(2n, Btc.len(prog)), Nat.is_le(Btc.len(prog), 40n)), Bool.or(Bool.not(Nat.is_eq(ver, 0n)), Bool.or(Nat.is_eq(Btc.len(prog), 20n), Nat.is_eq(Btc.len(prog), 32n)))) == True{} : Bool}, a1)
  +a2 = and_true(Bool.and(Nat.is_le(2n, Btc.len(prog)), Nat.is_le(Btc.len(prog), 40n)), Bool.or(Bool.not(Nat.is_eq(ver, 0n)), Bool.or(Nat.is_eq(Btc.len(prog), 20n), Nat.is_eq(Btc.len(prog), 32n))), both_r({Nat.is_le(ver, 16n) == True{} : Bool}, {Bool.and(Bool.and(Nat.is_le(2n, Btc.len(prog)), Nat.is_le(Btc.len(prog), 40n)), Bool.or(Bool.not(Nat.is_eq(ver, 0n)), Bool.or(Nat.is_eq(Btc.len(prog), 20n), Nat.is_eq(Btc.len(prog), 32n)))) == True{} : Bool}, a1))
  +a3 = and_true(Nat.is_le(2n, Btc.len(prog)), Nat.is_le(Btc.len(prog), 40n), both_l({Bool.and(Nat.is_le(2n, Btc.len(prog)), Nat.is_le(Btc.len(prog), 40n)) == True{} : Bool}, {Bool.or(Bool.not(Nat.is_eq(ver, 0n)), Bool.or(Nat.is_eq(Btc.len(prog), 20n), Nat.is_eq(Btc.len(prog), 32n))) == True{} : Bool}, a2))
  +hl = both_r({Nat.is_le(2n, Btc.len(prog)) == True{} : Bool}, {Nat.is_le(Btc.len(prog), 40n) == True{} : Bool}, a3)
  +tb = to5_bounds(prog, oct, hl)
  +bl = both_l({Addr.below(32n, Addr.to5(prog)) == True{} : Bool}, MNat.le(Btc.len(Addr.to5(prog)), 64n), tb)
  +b64 = both_r({Addr.below(32n, Addr.to5(prog)) == True{} : Bool}, MNat.le(Btc.len(Addr.to5(prog)), 64n), tb)
  fives : B32L.Fives(Con{ver, Addr.to5(prog)}) = (MNat.lt_of_le_of_lt(ver, 16n, 32n, hv, {==}), fives_of(Addr.to5(prog), below_true(32n, Addr.to5(prog), bl)))
  +f1 = MNat.add_le_add(B32.len(Addr.hrp(n)), 1n+Btc.len(Addr.to5(prog)), 4n, 65n, hrp_len(n), MNat.succ_le_succ(Btc.len(Addr.to5(prog)), 64n, b64))
  +fit = MNat.le_trans(Nat.add(Nat.add(B32.len(Addr.hrp(n)), 1n+Btc.len(Addr.to5(prog))), 7n), 76n, 90n, MNat.add_le_add(Nat.add(B32.len(Addr.hrp(n)), 1n+Btc.len(Addr.to5(prog))), 7n, 69n, 7n, f1, {==}), {==})
  %Equal.sym(Maybe<&2, B32.Parsed>, B32.decode(B32.encode(Addr.variant(ver), Addr.hrp(n), Con{ver, Addr.to5(prog)})), Some{B32.Parsed{Addr.variant(ver), Addr.hrp(n), Con{ver, Addr.to5(prog)}}}, B32L.roundtrip(Addr.variant(ver), Addr.hrp(n), Con{ver, Addr.to5(prog)}, hrp_valid(n), hrp_lower(n), fives, fit)) :
    {Addr.segwit.of(Addr.hrp(n2), _) == Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Some{Addr.Witness{ver, prog}}, None{}) : Maybe<&2, Addr.Witness>}
  %Equal.sym(Maybe<&2, List<&2, Nat>>, Addr.from5(Addr.to5(prog)), Some{prog}, Laws.convert_roundtrip(prog, oct)) :
    {Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Addr.segwit.prog(Addr.variant(ver), ver, _), None{}) == Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Some{Addr.Witness{ver, prog}}, None{}) : Maybe<&2, Addr.Witness>}
  %Equal.sym(Bool, Addr.variant.ok(Addr.variant(ver), ver), True{}, vok.k(Nat.is_eq(ver, 0n), ver, {==})) :
    {Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Bool.pick(Maybe<&2, Addr.Witness>, Bool.and(_, Addr.witness.ok(ver, prog)), Some{Addr.Witness{ver, prog}}, None{}), None{}) == Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Some{Addr.Witness{ver, prog}}, None{}) : Maybe<&2, Addr.Witness>}
  %Equal.sym(Bool, Addr.witness.ok(ver, prog), True{}, ok) :
    {Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Bool.pick(Maybe<&2, Addr.Witness>, Bool.and(True{}, _), Some{Addr.Witness{ver, prog}}, None{}), None{}) == Bool.pick(Maybe<&2, Addr.Witness>, String.eq(Addr.hrp(n), Addr.hrp(n2)), Some{Addr.Witness{ver, prog}}, None{}) : Maybe<&2, Addr.Witness>}
  {==}

def Laws.segwit_roundtrip(n, n2, ver, prog, oct, ok):
  sw.top(n, n2, ver, prog, oct, ok)

def u32_byte(+x: Nat, +hx: MNat.lt(x, 256n)) -> {U32.is_lt(U32.from_nat(x), 256) == True{} : Bool}:
  +hb = MNat.lt_trans(x, U32.to_nat(256), Lemmas.pow2(32n), hx, Lemmas.u32_to_nat_lt(256))
  %Equal.sym(Bool, U32.is_lt(U32.from_nat(x), 256), Nat.is_lt(U32.to_nat(U32.from_nat(x)), U32.to_nat(256)), Lemmas.u32_is_lt_nat(U32.from_nat(x), 256)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(x)), x, Lemmas.u32_to_from_nat(x, hb)) : {Nat.is_lt(_, U32.to_nat(256)) == True{} : Bool}
  hx

def chars_octs(+xs: List<&2, Nat>, +h: Below(256n, xs)) -> B58L.Octets(B58.chars(xs)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (+hx, +ht) = h
      (u32_byte(x, hx), chars_octs(t, ht))

def all_of(+xs: List<&2, Nat>, +h: Below(256n, xs)) -> B58P.All(256n, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      (+hx, +ht) = h
      (hx, all_of(t, ht))

def below_cat(+a: List<&2, Nat>, +b: List<&2, Nat>, +ha: Below(256n, a), +hb: Below(256n, b)) -> Below(256n, Btc.cat(a, b)):
  match a:
    case Nil{}:
      hb
    case Con{+x, +t}:
      (+hx, +ht) = ha
      (hx, below_cat(t, b, ht, hb))

def prefix_byte(+n: Addr.Network) -> MNat.lt(Addr.p2pkh.prefix(n), 256n):
  match n:
    case Addr.Main{}:
      {==}
    case Addr.Test{}:
      {==}
    case Addr.Signet{}:
      {==}
    case Addr.Regtest{}:
      {==}

def and_true_r(c: Bool) -> {Bool.and(c, True{}) == c : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def drop_nil(+c: List<&2, Nat>) -> {List.drop(&2, Nat, c, 0n) == c : List<&2, Nat>}:
  match c:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      {==}

def p2pkh.top(+n: Addr.Network, +n2: Addr.Network, +h: List<&2, Nat>, +c: List<&2, Nat>, +oh: Laws.Octets(h), +oc: Laws.Octets(c),
  +lh: {Btc.len(h) == 20n : Nat}, +lc: {Btc.len(c) == 4n : Nat}) -> {Addr.p2pkh.decode(n2, Addr.p2pkh.encode(n, h, c)) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}:
  +p = Addr.p2pkh.prefix(n)
  +bx : Below(256n, Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}) = (prefix_byte(n), below_cat(h, c, octets_below(h, oh), octets_below(c, oc)))
  +eL = Equal.trans(Nat, Btc.len(Btc.cat(h, c)), Nat.add(Btc.len(h), Btc.len(c)), 24n, MList.length_append(&2, Nat, h, c),
    Equal.trans(Nat, Nat.add(Btc.len(h), Btc.len(c)), Nat.add(20n, Btc.len(c)), 24n, Equal.cong(Nat, Nat, z => Nat.add(z, Btc.len(c)), Btc.len(h), 20n, lh),
      Equal.cong(Nat, Nat, z => Nat.add(20n, z), Btc.len(c), 4n, lc)))
  +le20 = le_rw_r(20n, 20n, Btc.len(h), Equal.sym(Nat, Btc.len(h), 20n, lh), MNat.le_refl(20n))
  +eT = Equal.trans(List<&2, Nat>, List.take(&2, Nat, Btc.cat(h, c), 20n), List.take(&2, Nat, h, 20n), h, MList.take_append_of_le_length(&2, Nat, h, c, 20n, le20),
    Equal.trans(List<&2, Nat>, List.take(&2, Nat, h, 20n), List.take(&2, Nat, h, Btc.len(h)), h, Equal.cong(Nat, List<&2, Nat>, z => List.take(&2, Nat, h, z), 20n, Btc.len(h), Equal.sym(Nat, Btc.len(h), 20n, lh)),
      MList.take_length(Nat, h)))
  +eD = Equal.trans(List<&2, Nat>, List.drop(&2, Nat, Btc.cat(h, c), 20n), Btc.cat(List.drop(&2, Nat, h, 20n), c), c, MList.drop_append_of_le_length(&2, Nat, h, c, 20n, le20),
    Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, c), List.drop(&2, Nat, h, 20n), Nil{},
      Equal.trans(List<&2, Nat>, List.drop(&2, Nat, h, 20n), List.drop(&2, Nat, h, Btc.len(h)), Nil{}, Equal.cong(Nat, List<&2, Nat>, z => List.drop(&2, Nat, h, z), 20n, Btc.len(h), Equal.sym(Nat, Btc.len(h), 20n, lh)),
        MList.drop_length(Nat, h))))
  %Equal.sym(Maybe<&2, String>, B58.decode(B58.encode(B58.chars(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}))), Some{B58.chars(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)})}, B58L.roundtrip(B58.chars(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}), chars_octs(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}, bx))) :
    {Addr.p2pkh.check(n2, Addr.check.of(_)) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  %Equal.sym(List<&2, Nat>, B58.octets(B58.chars(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)})), Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}, B58P.octets_chars(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}, all_of(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}, bx))) :
    {Addr.p2pkh.check(n2, Addr.check.cut(_, Nat.is_le(4n, Btc.len(_)))) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  %Equal.sym(Nat, Btc.len(Btc.cat(h, c)), 24n, eL) :
    {Addr.p2pkh.check(n2, Addr.check.cut(Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}, Nat.is_le(4n, 1n+_))) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  %Equal.sym(Nat, Btc.len(Btc.cat(h, c)), 24n, eL) :
    {Addr.p2pkh.check(n2, Some{Addr.Check{List.take(&2, Nat, Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}, Nat.sub(1n+_, 4n)), List.drop(&2, Nat, Con{Addr.p2pkh.prefix(n), Btc.cat(h, c)}, Nat.sub(1n+_, 4n))}}) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  %Equal.sym(List<&2, Nat>, List.take(&2, Nat, Btc.cat(h, c), 20n), h, eT) :
    {Addr.p2pkh.check(n2, Some{Addr.Check{Con{p, _}, List.drop(&2, Nat, Btc.cat(h, c), 20n)}}) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  %Equal.sym(List<&2, Nat>, List.drop(&2, Nat, Btc.cat(h, c), 20n), c, eD) :
    {Addr.p2pkh.check(n2, Some{Addr.Check{Con{p, h}, _}}) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  %Equal.sym(Nat, Btc.len(h), 20n, lh) :
    {Bool.pick(Maybe<&2, Addr.Check>, Bool.and(Nat.is_eq(p, Addr.p2pkh.prefix(n2)), Nat.is_eq(_, 20n)), Some{Addr.Check{h, c}}, None{}) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  %Equal.sym(Bool, Bool.and(Nat.is_eq(p, Addr.p2pkh.prefix(n2)), True{}), Nat.is_eq(p, Addr.p2pkh.prefix(n2)), and_true_r(Nat.is_eq(p, Addr.p2pkh.prefix(n2)))) :
    {Bool.pick(Maybe<&2, Addr.Check>, _, Some{Addr.Check{h, c}}, None{}) == Bool.pick(Maybe<&2, Addr.Check>, Nat.is_eq(Addr.p2pkh.prefix(n), Addr.p2pkh.prefix(n2)), Some{Addr.Check{h, c}}, None{}) : Maybe<&2, Addr.Check>}
  {==}

def Laws.p2pkh_roundtrip(n, n2, h, c, oh, oc, lh, lc):
  p2pkh.top(n, n2, h, c, oh, oc, lh, lc)


def b39.idx.inc(+m: Maybe<&2, Nat>, +x: String, +t: List<&2, String>, +w: String, +i: Nat, +em: {Bip39.index(t, w) == m : Maybe<&2, Nat>},
  +e: {Bip39.index.inc(m) == Some{i} : Maybe<&2, Nat>},
  ih: @j:Nat -> {Bip39.index(t, w) == Some{j} : Maybe<&2, Nat>} -> {Bip39.word(t, j) == Some{w} : Maybe<&2, String>}) ->
  {Bip39.word(Con{x, t}, i) == Some{w} : Maybe<&2, String>}:
  match m:
    case None{}:
      Empty.absurd({Bip39.word(Con{x, t}, i) == Some{w} : Maybe<&2, String>}, none_some(Nat, i, e))
    case Some{+j}:
      +ei = some_inj(Nat, 0n, 1n+j, i, e)
      %ei : {Bip39.word(Con{x, t}, _) == Some{w} : Maybe<&2, String>}
      ih(j, em)

def b39.idx.at(hit: Bool, +x: String, +t: List<&2, String>, +w: String, +i: Nat, +eh: {String.eq(x, w) == hit : Bool},
  +e: {Bip39.index.at(hit, Bip39.index(t, w)) == Some{i} : Maybe<&2, Nat>},
  ih: @j:Nat -> {Bip39.index(t, w) == Some{j} : Maybe<&2, Nat>} -> {Bip39.word(t, j) == Some{w} : Maybe<&2, String>}) ->
  {Bip39.word(Con{x, t}, i) == Some{w} : Maybe<&2, String>}:
  match hit:
    case True{}:
      +ei = some_inj(Nat, 0n, 0n, i, e)
      %ei : {Bip39.word(Con{x, t}, _) == Some{w} : Maybe<&2, String>}
      %MStr.eq_of_eq_true(x, w, eh) : {Some{x} == Some{_} : Maybe<&2, String>}
      {==}
    case False{}:
      b39.idx.inc(Bip39.index(t, w), x, t, w, i, {==}, e, ih)

def b39.idx(+wl: List<&2, String>, +w: String, +i: Nat, +e: {Bip39.index(wl, w) == Some{i} : Maybe<&2, Nat>}) -> {Bip39.word(wl, i) == Some{w} : Maybe<&2, String>}:
  match wl:
    case Nil{}:
      Empty.absurd({Bip39.word(Nil{}, i) == Some{w} : Maybe<&2, String>}, none_some(Nat, i, e))
    case Con{+x, +t}:
      b39.idx.at(String.eq(x, w), x, t, w, i, {==}, e, +j => +ej => b39.idx(t, w, j, ej))

def b39.ind.c(+m1: Maybe<&2, Nat>, +m2: Maybe<&2, List<&2, Nat>>, +wl: List<&2, String>, +w: String, +t: List<&2, String>, +ix: List<&2, Nat>,
  +e1: {Bip39.index(wl, w) == m1 : Maybe<&2, Nat>}, +e2: {Bip39.indices(wl, t) == m2 : Maybe<&2, List<&2, Nat>>},
  +e: {Bip39.indices.cons(m1, m2) == Some{ix} : Maybe<&2, List<&2, Nat>>},
  ih: @r:List<&2, Nat> -> {Bip39.indices(wl, t) == Some{r} : Maybe<&2, List<&2, Nat>>} -> {Bip39.words(wl, r) == Some{t} : Maybe<&2, List<&2, String>>}) ->
  {Bip39.words(wl, ix) == Some{Con{w, t}} : Maybe<&2, List<&2, String>>}:
  match m1 m2:
    case Some{+i} Some{+r}:
      +ex = some_inj(List<&2, Nat>, Nil{}, Con{i, r}, ix, e)
      %ex : {Bip39.words(wl, _) == Some{Con{w, t}} : Maybe<&2, List<&2, String>>}
      %Equal.sym(Maybe<&2, String>, Bip39.word(wl, i), Some{w}, b39.idx(wl, w, i, e1)) : {Bip39.words.cons(_, Bip39.words(wl, r)) == Some{Con{w, t}} : Maybe<&2, List<&2, String>>}
      %Equal.sym(Maybe<&2, List<&2, String>>, Bip39.words(wl, r), Some{t}, ih(r, e2)) : {Bip39.words.cons(Some{w}, _) == Some{Con{w, t}} : Maybe<&2, List<&2, String>>}
      {==}
    case Some{+i} None{}:
      Empty.absurd({Bip39.words(wl, ix) == Some{Con{w, t}} : Maybe<&2, List<&2, String>>}, none_some(List<&2, Nat>, ix, e))
    case None{} _:
      Empty.absurd({Bip39.words(wl, ix) == Some{Con{w, t}} : Maybe<&2, List<&2, String>>}, none_some(List<&2, Nat>, ix, e))

def b39.ind(+ws: List<&2, String>, +wl: List<&2, String>, +ix: List<&2, Nat>, +e: {Bip39.indices(wl, ws) == Some{ix} : Maybe<&2, List<&2, Nat>>}) -> {Bip39.words(wl, ix) == Some{ws} : Maybe<&2, List<&2, String>>}:
  match ws:
    case Nil{}:
      +ex = some_inj(List<&2, Nat>, Nil{}, Nil{}, ix, e)
      %ex : {Bip39.words(wl, _) == Some{Nil{}} : Maybe<&2, List<&2, String>>}
      {==}
    case Con{+w, +t}:
      b39.ind.c(Bip39.index(wl, w), Bip39.indices(wl, t), wl, w, t, ix, {==}, {==}, e, +r => +er => b39.ind(t, wl, r, er))

def Laws.index_roundtrip(wl, ws, ix, e):
  b39.ind(ws, wl, ix, e)


def b39.len_stream(+w: Nat, +xs: List<&2, Nat>) -> {Btc.len(Addr.stream(w, xs)) == Nat.mul(Btc.len(xs), w) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %MList.length_append_sym(&2, Nat, Addr.bits(w, x), Addr.stream(w, t)) : {_ == Nat.mul(1n+Btc.len(t), w) : Nat}
      %Equal.sym(Nat, Btc.len(Addr.bits(w, x)), w, bits_len(w, x)) : {Nat.add(_, Btc.len(Addr.stream(w, t))) == Nat.mul(1n+Btc.len(t), w) : Nat}
      %Equal.sym(Nat, Btc.len(Addr.stream(w, t)), Nat.mul(Btc.len(t), w), b39.len_stream(w, t)) : {Nat.add(w, _) == Nat.mul(1n+Btc.len(t), w) : Nat}
      {==}

def b39.len_conc(+n: Nat, +gs: List<&2, List<&2, Nat>>, +al: AllLen(n, gs)) -> {Btc.len(conc(gs)) == Nat.mul(List.length(&2, List<&2, Nat>, gs), n) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      (+el, +alt) = al
      %MList.length_append_sym(&2, Nat, g, conc(t)) : {_ == Nat.mul(1n+List.length(&2, List<&2, Nat>, t), n) : Nat}
      %Equal.sym(Nat, Btc.len(g), n, el) : {Nat.add(_, Btc.len(conc(t))) == Nat.mul(1n+List.length(&2, List<&2, Nat>, t), n) : Nat}
      %Equal.sym(Nat, Btc.len(conc(t)), Nat.mul(List.length(&2, List<&2, Nat>, t), n), b39.len_conc(n, t, alt)) : {Nat.add(n, _) == Nat.mul(1n+List.length(&2, List<&2, Nat>, t), n) : Nat}
      {==}

def b39.len_values(+gs: List<&2, List<&2, Nat>>) -> {Btc.len(Addr.values(gs)) == List.length(&2, List<&2, Nat>, gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      %Equal.sym(Nat, Btc.len(Addr.values(t)), List.length(&2, List<&2, Nat>, t), b39.len_values(t)) : {1n+_ == 1n+List.length(&2, List<&2, Nat>, t) : Nat}
      {==}

def b39.len_nil(+xs: List<&2, Nat>, +h: {Btc.len(xs) == 0n : Nat}) -> {xs == Nil{} : List<&2, Nat>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      Empty.absurd({Con{x, t} == Nil{} : List<&2, Nat>}, MNat.succ_ne_zero(Btc.len(t))(h))

def b39.below2(+bs: List<&2, Nat>, +h: Below(2n, bs)) -> Bits(bs):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +t}:
      (+h0, +ht) = h
      (h0, b39.below2(t, ht))

def b39.below_vals(+w: Nat, +gs: List<&2, List<&2, Nat>>, +al: AllLen(w, gs), +ab: AllBits(gs)) -> {Addr.below(Addr.pow2(w), Addr.values(gs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +t}:
      (+el, +alt) = al
      (+bg, +abt) = ab
      +hv = lt_rw_r(Addr.value(g), Addr.pow2(Btc.len(g)), Addr.pow2(w), Equal.cong(Nat, Nat, z => Addr.pow2(z), Btc.len(g), w, el), val_lt(g, bg))
      %Equal.sym(Bool, Nat.is_lt(Addr.value(g), Addr.pow2(w)), True{}, hv) : {Bool.and(_, Addr.below(Addr.pow2(w), Addr.values(t))) == True{} : Bool}
      b39.below_vals(w, t, alt, abt)

def b39.groups_exact(+n: Nat, +ds: List<&2, Nat>, +rest: List<&2, Nat>) ->
  {Addr.groups(n, Btc.len(ds), Btc.cat(Addr.stream(n, ds), rest)) == Btc.Got{bmap(n, ds), rest} : Btc.Got<List<&2, List<&2, Nat>>>}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      +B = Addr.bits(n, d)
      +R = Btc.cat(Addr.stream(n, t), rest)
      %ssoc(B, Addr.stream(n, t), rest) :
        {Addr.groups(n, 1n+Btc.len(t), _) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      %bits_len(n, d) : {Addr.group.of(Btc.rbytes(_, Btc.cat(B, R)), Btc.cat(B, R), +r => Addr.groups(n, Btc.len(t), r)) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(Btc.len(B), Btc.cat(B, R)), G(List<&2, Nat>, B, R), rt_bytes(B, R)) :
        {Addr.group.of(_, Btc.cat(B, R), +r => Addr.groups(n, Btc.len(t), r)) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      %Equal.sym(Btc.Got<List<&2, List<&2, Nat>>>, Addr.groups(n, Btc.len(t), R), Btc.Got{bmap(n, t), rest}, b39.groups_exact(n, t, rest)) :
        {Addr.group.cons(B, _) == Btc.Got{Con{B, bmap(n, t)}, rest} : Btc.Got<List<&2, List<&2, Nat>>>}
      {==}

def GCat(+n: Nat, +bs: List<&2, Nat>, g: Btc.Got<List<&2, List<&2, Nat>>>) -> Data:
  match g:
    case Btc.Got{+gs, +r}:
      Laws.Both({Btc.cat(conc(gs), r) == bs : List<&2, Nat>}, AllLen(n, gs))

def gc.cons(+m: Nat, +x: List<&2, Nat>, +r: List<&2, Nat>, +bs: List<&2, Nat>, +gr: Btc.Got<List<&2, List<&2, Nat>>>, +ih: GCat(1n+m, r, gr),
  +sp: Laws.Both({bs == Btc.cat(x, r) : List<&2, Nat>}, {Btc.len(x) == 1n+m : Nat})) -> GCat(1n+m, bs, Addr.group.cons(x, gr)):
  match gr:
    case Btc.Got{+gs, +rr}:
      (+ec, +al) = ih
      (+eb, +el) = sp
      +e1 = Equal.trans(List<&2, Nat>, Btc.cat(Btc.cat(x, conc(gs)), rr), Btc.cat(x, Btc.cat(conc(gs), rr)), bs,
        Equal.sym(List<&2, Nat>, Btc.cat(x, Btc.cat(conc(gs), rr)), Btc.cat(Btc.cat(x, conc(gs)), rr), ssoc(x, conc(gs), rr)),
        Equal.trans(List<&2, Nat>, Btc.cat(x, Btc.cat(conc(gs), rr)), Btc.cat(x, r), bs,
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(x, z), Btc.cat(conc(gs), rr), r, ec), Equal.sym(List<&2, Nat>, bs, Btc.cat(x, r), eb)))
      (e1, (el, al))

def gc.of(+m: Nat, +g: Nat, +mm: Maybe<&2, Btc.Got<List<&2, Nat>>>, +bs: List<&2, Nat>, +em: {Btc.rbytes(1n+m, bs) == mm : Maybe<&2, Btc.Got<List<&2, Nat>>>},
  ih: @r:List<&2, Nat> -> GCat(1n+m, r, Addr.groups(1n+m, g, r))) -> GCat(1n+m, bs, Addr.group.of(mm, bs, +r => Addr.groups(1n+m, g, r))):
  match mm:
    case None{}:
      ({==}, Unit{})
    case Some{Btc.Got{+x, +r}}:
      gc.cons(m, x, r, bs, Addr.groups(1n+m, g, r), ih(r), rb_split(1n+m, bs, x, r, em))

def b39.groups_cat(+m: Nat, +f: Nat, +bs: List<&2, Nat>) -> GCat(1n+m, bs, Addr.groups(1n+m, f, bs)):
  match f:
    case 0n:
      ({==}, Unit{})
    case 1n+g:
      gc.of(m, g, Btc.rbytes(1n+m, bs), bs, {==}, +r => b39.groups_cat(m, g, r))


def mr.g(+gr: Btc.Got<List<&2, List<&2, Nat>>>, +ent: List<&2, Nat>, +cs: List<&2, Nat>, +L: Nat, +g: Nat, +N: Nat, +eLen: {Btc.len(Btc.cat(Addr.stream(8n, ent), cs)) == N : Nat}, +eL: {Btc.len(ent) == L : Nat},
  +oe: Laws.Octets(ent), +bcs: Bits(cs), +eM: {Nat.mod(N, 11n) == 0n : Nat}, +eG: {Nat.div(N, 11n) == g : Nat},
  +eok: {Bip39.count.ok(g) == True{} : Bool}, +ef: {Nat.mul(Nat.div(g, 3n), 4n) == L : Nat}, +sp: GSpec(11n, Btc.cat(Addr.stream(8n, ent), cs), gr)) ->
  {Bip39.from_indices(Addr.values(Addr.got.val(gr))) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}:
  match gr:
    case Btc.Got{+gs, +r}:
      (+eG0, +rest) = sp
      (+al, +lr) = rest
      +S = Btc.cat(Addr.stream(8n, ent), cs)
      +c = List.length(&2, List<&2, Nat>, gs)
      +lrn = Btc.len(r)
      +cn = Nat.mul(c, 11n)
      +eA = Equal.trans(Nat, Nat.add(cn, lrn), Btc.len(Btc.cat(conc(gs), r)), N,
        Equal.trans(Nat, Nat.add(cn, lrn), Nat.add(Btc.len(conc(gs)), lrn), Btc.len(Btc.cat(conc(gs), r)),
          Equal.cong(Nat, Nat, z => Nat.add(z, lrn), cn, Btc.len(conc(gs)), Equal.sym(Nat, Btc.len(conc(gs)), cn, b39.len_conc(11n, gs, al))),
          MList.length_append_sym(&2, Nat, conc(gs), r)),
        Equal.trans(Nat, Btc.len(Btc.cat(conc(gs), r)), Btc.len(S), N, Equal.cong(List<&2, Nat>, Nat, z => Btc.len(z), Btc.cat(conc(gs), r), S, eG0), eLen))
      +eR0 = Equal.trans(Nat, lrn, Nat.mod(lrn, 11n), 0n, Equal.sym(Nat, Nat.mod(lrn, 11n), lrn, MNat.mod_eq_of_lt(lrn, 11n, lr)),
        Equal.trans(Nat, Nat.mod(lrn, 11n), Nat.mod(Nat.add(lrn, cn), 11n), 0n, MNat.add_mul_mod_self_right_sym(lrn, 11n, c),
          Equal.trans(Nat, Nat.mod(Nat.add(lrn, cn), 11n), Nat.mod(N, 11n), 0n,
            Equal.cong(Nat, Nat, z => Nat.mod(z, 11n), Nat.add(lrn, cn), N, Equal.trans(Nat, Nat.add(lrn, cn), Nat.add(cn, lrn), N, MNat.add_comm(lrn, cn), eA)),
            eM)))
      +eRn = b39.len_nil(r, eR0)
      +eCS = Equal.trans(List<&2, Nat>, conc(gs), Btc.cat(conc(gs), Nil{}), S, MList.append_nil_sym(&2, Nat, conc(gs)),
        Equal.trans(List<&2, Nat>, Btc.cat(conc(gs), Nil{}), Btc.cat(conc(gs), r), S, Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(conc(gs), z), Nil{}, r, Equal.sym(List<&2, Nat>, r, Nil{}, eRn)), eG0))
      +eNc = Equal.trans(Nat, cn, Nat.add(cn, 0n), N, MNat.add_zero_sym(cn),
        Equal.trans(Nat, Nat.add(cn, 0n), Nat.add(cn, lrn), N, Equal.cong(Nat, Nat, z => Nat.add(cn, z), 0n, lrn, Equal.sym(Nat, lrn, 0n, eR0)), eA))
      +eC = Equal.trans(Nat, c, Nat.div(cn, 11n), g, MNat.mul_div_cancel_sym(c, 10n),
        Equal.trans(Nat, Nat.div(cn, 11n), Nat.div(N, 11n), g, Equal.cong(Nat, Nat, z => Nat.div(z, 11n), cn, N, eNc), eG))
      +eLV = Equal.trans(Nat, Btc.len(Addr.values(gs)), c, g, b39.len_values(gs), eC)
      +bS = bits_cat(Addr.stream(8n, ent), cs, bits_stream(8n, ent, octets_below(ent, oe)), bcs)
      +ab = bits_conc(gs, bits_app_l(conc(gs), r, bits_rw(Btc.cat(conc(gs), r), S, eG0, bS)))
      +vs = values_stream(11n, gs, al, ab)
      +bV = b39.below_vals(11n, gs, al, ab)
      %Equal.sym(Bool, Addr.below(2048n, Addr.values(gs)), True{}, bV) : {Bip39.from_indices.ok(Bool.and(_, Bip39.count.ok(Btc.len(Addr.values(gs)))), Addr.values(gs)) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(Nat, Btc.len(Addr.values(gs)), g, eLV) : {Bip39.from_indices.ok(Bool.and(True{}, Bip39.count.ok(_)), Addr.values(gs)) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(Bool, Bip39.count.ok(g), True{}, eok) : {Bip39.from_indices.ok(Bool.and(True{}, _), Addr.values(gs)) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(Nat, Btc.len(Addr.values(gs)), g, eLV) : {Some{Bip39.split.of(Addr.groups(8n, Nat.mul(Nat.div(_, 3n), 4n), Addr.stream(11n, Addr.values(gs))))} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(Nat, Nat.mul(Nat.div(g, 3n), 4n), L, ef) : {Some{Bip39.split.of(Addr.groups(8n, _, Addr.stream(11n, Addr.values(gs))))} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %eL : {Some{Bip39.split.of(Addr.groups(8n, _, Addr.stream(11n, Addr.values(gs))))} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(List<&2, Nat>, Addr.stream(11n, Addr.values(gs)), conc(gs), vs) : {Some{Bip39.split.of(Addr.groups(8n, Btc.len(ent), _))} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(List<&2, Nat>, conc(gs), S, eCS) : {Some{Bip39.split.of(Addr.groups(8n, Btc.len(ent), _))} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(Btc.Got<List<&2, List<&2, Nat>>>, Addr.groups(8n, Btc.len(ent), S), Btc.Got{bmap(8n, ent), cs}, b39.groups_exact(8n, ent, cs)) : {Some{Bip39.split.of(_)} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      %Equal.sym(List<&2, Nat>, Addr.values(bmap(8n, ent)), ent, values_bits(8n, ent, octets_below(ent, oe))) : {Some{Bip39.Split{_, cs}} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}
      {==}

def mr.k(+ent: List<&2, Nat>, +cs: List<&2, Nat>, +L: Nat, +k: Nat, +N: Nat, +g: Nat, +eL: {Btc.len(ent) == L : Nat}, +ek: {Btc.len(cs) == k : Nat},
  +oe: Laws.Octets(ent), +bc: {Addr.below(2n, cs) == True{} : Bool}, +eN: {Nat.add(Nat.mul(L, 8n), k) == N : Nat}, +eM: {Nat.mod(N, 11n) == 0n : Nat},
  +eG: {Nat.div(N, 11n) == g : Nat}, +eok: {Bip39.count.ok(g) == True{} : Bool}, +ef: {Nat.mul(Nat.div(g, 3n), 4n) == L : Nat}) ->
  {Bip39.from_indices(Bip39.to_indices(ent, cs)) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}:
  +S = Btc.cat(Addr.stream(8n, ent), cs)
  +ls = Btc.len(Addr.stream(8n, ent))
  +eLen = Equal.trans(Nat, Btc.len(S), Nat.add(ls, Btc.len(cs)), N, MList.length_append(&2, Nat, Addr.stream(8n, ent), cs),
    Equal.trans(Nat, Nat.add(ls, Btc.len(cs)), Nat.add(Nat.mul(Btc.len(ent), 8n), Btc.len(cs)), N,
      Equal.cong(Nat, Nat, z => Nat.add(z, Btc.len(cs)), ls, Nat.mul(Btc.len(ent), 8n), b39.len_stream(8n, ent)),
      Equal.trans(Nat, Nat.add(Nat.mul(Btc.len(ent), 8n), Btc.len(cs)), Nat.add(Nat.mul(L, 8n), Btc.len(cs)), N,
        Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 8n), Btc.len(cs)), Btc.len(ent), L, eL),
        Equal.trans(Nat, Nat.add(Nat.mul(L, 8n), Btc.len(cs)), Nat.add(Nat.mul(L, 8n), k), N,
          Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(L, 8n), z), Btc.len(cs), k, ek), eN))))
  mr.g(Addr.groups(11n, Btc.len(S), S), ent, cs, L, g, N, eLen, eL, oe, b39.below2(cs, below_true(2n, cs, bc)), eM, eG, eok, ef,
    groups_spec(10n, Btc.len(S), S, MNat.le_refl(Btc.len(S))))

def mr.s(+s: Bip39.Strength, +ent: List<&2, Nat>, +cs: List<&2, Nat>, +oe: Laws.Octets(ent), +bc: {Addr.below(2n, cs) == True{} : Bool},
  +le: {Btc.len(ent) == Bip39.octets(s) : Nat}, +lc: {Btc.len(cs) == Nat.div(Bip39.octets(s), 4n) : Nat}) ->
  {Bip39.from_indices(Bip39.to_indices(ent, cs)) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}:
  match s:
    case Bip39.S128{}:
      mr.k(ent, cs, 16n, 4n, 132n, 12n, le, lc, oe, bc, {==}, {==}, {==}, {==}, {==})
    case Bip39.S160{}:
      mr.k(ent, cs, 20n, 5n, 165n, 15n, le, lc, oe, bc, {==}, {==}, {==}, {==}, {==})
    case Bip39.S192{}:
      mr.k(ent, cs, 24n, 6n, 198n, 18n, le, lc, oe, bc, {==}, {==}, {==}, {==}, {==})
    case Bip39.S224{}:
      mr.k(ent, cs, 28n, 7n, 231n, 21n, le, lc, oe, bc, {==}, {==}, {==}, {==}, {==})
    case Bip39.S256{}:
      mr.k(ent, cs, 32n, 8n, 264n, 24n, le, lc, oe, bc, {==}, {==}, {==}, {==}, {==})

def Laws.mnemonic_roundtrip(s, ent, cs, oe, bc, le, lc):
  mr.s(s, ent, cs, oe, bc, le, lc)

def b39.prefix(+n: Nat, +xs: List<&2, Nat>, +h: Bits(xs)) ->
  {Addr.below(2n, List.take(&2, Nat, xs, n)) == True{} : Bool}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+k Con{+x, +tail}:
      (+bit, +rest) = h
      %Equal.sym(Bool, Nat.is_lt(x, 2n), True{}, bit) : {Bool.and(_, Addr.below(2n, List.take(&2, Nat, tail, k))) == True{} : Bool}
      b39.prefix(k, tail, rest)

def b39.full(+ent: List<&2, Nat>, +first: Nat, +rest: List<&2, Nat>, +oe: Laws.Octets(ent), +byte: MNat.lt(first, 256n), +length: {Btc.len(ent) == 32n : Nat}) ->
  {Bip39.from_indices(Bip39.to_indices(ent, Bip39.checksum(32n, first <> rest))) ==
    Some{Bip39.Split{ent, Bip39.checksum(32n, first <> rest)}} : Maybe<&2, Bip39.Split>}:
  match rest:
    case Nil{}:
      mr.s(Bip39.S256{}, ent, Addr.bits(8n, first), oe, b39.prefix(8n, Addr.bits(8n, first), bits_of(8n, first, byte)), length, {==})
    case Con{_, _}:
      mr.s(Bip39.S256{}, ent, Addr.bits(8n, first), oe, b39.prefix(8n, Addr.bits(8n, first), bits_of(8n, first, byte)), length, {==})

law generated_indices:
  for +ent: List<&2, Nat>
  for +first: Nat
  for +rest: List<&2, Nat>
  for +oe: Laws.Octets(ent)
  for +byte: MNat.lt(first, 256n)
  for +long: Bool
  for +length: {Btc.len(ent) == Bool.pick(Nat, long, 32n, 16n) : Nat}
  {Bip39.from_indices(Bip39.to_indices(ent, Bip39.checksum(Btc.len(ent), first <> rest))) ==
    Some{Bip39.Split{ent, Bip39.checksum(Btc.len(ent), first <> rest)}} : Maybe<&2, Bip39.Split>}

def generated_indices(ent, first, rest, oe, byte, long, length):
  match long:
    case False{}:
      %Equal.sym(Nat, Btc.len(ent), 16n, length) :
        {Bip39.from_indices(Bip39.to_indices(ent, Bip39.checksum(_, first <> rest))) == Some{Bip39.Split{ent, Bip39.checksum(_, first <> rest)}} : Maybe<&2, Bip39.Split>}
      mr.s(Bip39.S128{}, ent, Bip39.checksum(16n, first <> rest), oe, b39.prefix(4n, Addr.bits(8n, first), bits_of(8n, first, byte)), length, {==})
    case True{}:
      %Equal.sym(Nat, Btc.len(ent), 32n, length) :
        {Bip39.from_indices(Bip39.to_indices(ent, Bip39.checksum(_, first <> rest))) == Some{Bip39.Split{ent, Bip39.checksum(_, first <> rest)}} : Maybe<&2, Bip39.Split>}
      b39.full(ent, first, rest, oe, byte, length)

def b39.sp.e(s: Bip39.Split) -> List<&2, Nat>:
  match s:
    case Bip39.Split{+e, +c}:
      e

def b39.sp.c(s: Bip39.Split) -> List<&2, Nat>:
  match s:
    case Bip39.Split{+e, +c}:
      c

def mc.g(+gr: Btc.Got<List<&2, List<&2, Nat>>>, +ix: List<&2, Nat>, +ent: List<&2, Nat>, +cs: List<&2, Nat>, +bl: Below(2048n, ix), +sp: GCat(8n, Addr.stream(11n, ix), gr),
  +h: {Some{Bip39.split.of(gr)} == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}) -> {Bip39.to_indices(ent, cs) == ix : List<&2, Nat>}:
  match gr:
    case Btc.Got{+gs, +r}:
      (+eT, +al) = sp
      +es = some_inj(Bip39.Split, Bip39.Split{Nil{}, Nil{}}, Bip39.Split{Addr.values(gs), r}, Bip39.Split{ent, cs}, h)
      +ee = Equal.cong(Bip39.Split, List<&2, Nat>, z => b39.sp.e(z), Bip39.Split{Addr.values(gs), r}, Bip39.Split{ent, cs}, es)
      +ec = Equal.cong(Bip39.Split, List<&2, Nat>, z => b39.sp.c(z), Bip39.Split{Addr.values(gs), r}, Bip39.Split{ent, cs}, es)
      +T = Addr.stream(11n, ix)
      +T2 = Btc.cat(T, Nil{})
      +ab = bits_conc(gs, bits_app_l(conc(gs), r, bits_rw(Btc.cat(conc(gs), r), T, eT, bits_stream(11n, ix, bl))))
      +vs = values_stream(8n, gs, al, ab)
      +S2 = Btc.cat(Addr.stream(8n, Addr.values(gs)), r)
      +eS = Equal.trans(List<&2, Nat>, S2, Btc.cat(conc(gs), r), T2, Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Btc.cat(z, r), Addr.stream(8n, Addr.values(gs)), conc(gs), vs),
        Equal.trans(List<&2, Nat>, Btc.cat(conc(gs), r), T, T2, eT, MList.append_nil_sym(&2, Nat, T)))
      +e1 = Equal.cong(List<&2, Nat>, List<&2, Nat>, z => Addr.values(Addr.got.val(Addr.groups(11n, Btc.len(z), z))), S2, T2, eS)
      +hf = MNat.le_trans(Btc.len(ix), Btc.len(T), Btc.len(T2), len_stream_ge(10n, ix), len_app_l(T, Nil{}))
      +e2 = Equal.cong(Btc.Got<List<&2, List<&2, Nat>>>, List<&2, Nat>, z => Addr.values(Addr.got.val(z)), Addr.groups(11n, Btc.len(T2), T2), Btc.Got{bmap(11n, ix), Nil{}},
        groups_stream(11n, ix, Nil{}, Btc.len(T2), {==}, hf))
      %ee : {Bip39.to_indices(_, cs) == ix : List<&2, Nat>}
      %ec : {Bip39.to_indices(Addr.values(gs), _) == ix : List<&2, Nat>}
      Equal.trans(List<&2, Nat>, Addr.values(Addr.got.val(Addr.groups(11n, Btc.len(S2), S2))), Addr.values(Addr.got.val(Addr.groups(11n, Btc.len(T2), T2))), ix, e1,
        Equal.trans(List<&2, Nat>, Addr.values(Addr.got.val(Addr.groups(11n, Btc.len(T2), T2))), Addr.values(bmap(11n, ix)), ix, e2, values_bits(11n, ix, bl)))

def mc.c(c: Bool, +ix: List<&2, Nat>, +ent: List<&2, Nat>, +cs: List<&2, Nat>, +ec: {Bool.and(Addr.below(2048n, ix), Bip39.count.ok(Btc.len(ix))) == c : Bool},
  +h: {Bip39.from_indices.ok(c, ix) == Some{Bip39.Split{ent, cs}} : Maybe<&2, Bip39.Split>}) -> {Bip39.to_indices(ent, cs) == ix : List<&2, Nat>}:
  match c:
    case False{}:
      Empty.absurd({Bip39.to_indices(ent, cs) == ix : List<&2, Nat>}, none_some(Bip39.Split, Bip39.Split{ent, cs}, h))
    case True{}:
      +a = and_true(Addr.below(2048n, ix), Bip39.count.ok(Btc.len(ix)), ec)
      +bl = below_true(2048n, ix, both_l({Addr.below(2048n, ix) == True{} : Bool}, {Bip39.count.ok(Btc.len(ix)) == True{} : Bool}, a))
      +T = Addr.stream(11n, ix)
      +F = Nat.mul(Nat.div(Btc.len(ix), 3n), 4n)
      mc.g(Addr.groups(8n, F, T), ix, ent, cs, bl, b39.groups_cat(7n, F, T), h)

def Laws.mnemonic_canonical(ix, ent, cs, e):
  mc.c(Bool.and(Addr.below(2048n, ix), Bip39.count.ok(Btc.len(ix))), ix, ent, cs, {==}, e)


def b32.rb(+n: Nat, +xs: List<&2, Nat>, +rest: List<&2, Nat>, +h: {Btc.len(xs) == n : Nat}) -> {Btc.rbytes(n, Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}:
  %h : {Btc.rbytes(_, Btc.cat(xs, rest)) == G(List<&2, Nat>, xs, rest) : Maybe<&2, Btc.Got<List<&2, Nat>>>}
  rt_bytes(xs, rest)

def b32.be_len(+x: Nat) -> {Btc.len(Bip32.be4(x)) == 4n : Nat}:
  MList.length_reverse(&2, Nat, Btc.le(4n, x))

def b32.be_of(+x: Nat, +h: Laws.W32(x)) -> {Bip32.be.of(Bip32.be4(x)) == x : Nat}:
  %Equal.sym(List<&2, Nat>, List.reverse(&2, Nat, List.reverse(&2, Nat, Btc.le(4n, x))), Btc.le(4n, x), MList.reverse_reverse(&2, Nat, Btc.le(4n, x))) :
    {Bip32.be.val(Btc.rle(4n, _)) == x : Nat}
  %Equal.sym(Maybe<&2, Btc.Got<Nat>>, Btc.rle(4n, Btc.le(4n, x)), G(Nat, x, Nil{}), rt_le_end(x, h)) : {Bip32.be.val(_) == x : Nat}
  {==}

def b32.pub2(i: Nat, +t: List<&2, Nat>, +h: {Bool.or(Nat.is_eq(2n+i, 2n), Nat.is_eq(2n+i, 3n)) == True{} : Bool}) ->
  {Bip32.key.of(Con{2n+i, t}) == Some{Bip32.Public{Con{2n+i, t}}} : Maybe<&2, Bip32.Key>}:
  match i:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 2n+q:
      Empty.absurd({Bip32.key.of(Con{4n+q, t}) == Some{Bip32.Public{Con{4n+q, t}}} : Maybe<&2, Bip32.Key>}, no(h))

def b32.pub1(j: Nat, +t: List<&2, Nat>, +h: {Bool.or(Nat.is_eq(1n+j, 2n), Nat.is_eq(1n+j, 3n)) == True{} : Bool}) ->
  {Bip32.key.of(Con{1n+j, t}) == Some{Bip32.Public{Con{1n+j, t}}} : Maybe<&2, Bip32.Key>}:
  match j:
    case 0n:
      Empty.absurd({Bip32.key.of(Con{1n, t}) == Some{Bip32.Public{Con{1n, t}}} : Maybe<&2, Bip32.Key>}, no(h))
    case 1n+i:
      b32.pub2(i, t, h)

def b32.pub(b: Nat, +t: List<&2, Nat>, +h: {Bool.or(Nat.is_eq(b, 2n), Nat.is_eq(b, 3n)) == True{} : Bool}) ->
  {Bip32.key.of(Con{b, t}) == Some{Bip32.Public{Con{b, t}}} : Maybe<&2, Bip32.Key>}:
  match b:
    case 0n:
      Empty.absurd({Bip32.key.of(Con{0n, t}) == Some{Bip32.Public{Con{0n, t}}} : Maybe<&2, Bip32.Key>}, no(h))
    case 1n+j:
      b32.pub1(j, t, h)

def b32.key(+v: Nat, +d: Nat, +fp: List<&2, Nat>, +c: Nat, +cc: List<&2, Nat>, +k: Bip32.Key, +hk: Laws.KeyOk(k)) ->
  {Bip32.rd.key(v, d, fp, c, cc, Btc.rbytes(33n, Bip32.key.octets(k))) == Some{Bip32.Ext{v, d, fp, c, cc, k}} : Maybe<&2, Bip32.Ext>}:
  match k:
    case Bip32.Private{+x}:
      %MList.append_nil(&2, Nat, Con{0n, x}) : {Bip32.rd.key(v, d, fp, c, cc, Btc.rbytes(33n, _)) == Some{Bip32.Ext{v, d, fp, c, cc, Bip32.Private{x}}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(33n, Btc.cat(Con{0n, x}, Nil{})), G(List<&2, Nat>, Con{0n, x}, Nil{}), b32.rb(33n, Con{0n, x}, Nil{}, Equal.cong(Nat, Nat, z => 1n+z, Btc.len(x), 32n, hk))) :
        {Bip32.rd.key(v, d, fp, c, cc, _) == Some{Bip32.Ext{v, d, fp, c, cc, Bip32.Private{x}}} : Maybe<&2, Bip32.Ext>}
      {==}
    case Bip32.Public{Nil{}}:
      Empty.absurd({Bip32.rd.key(v, d, fp, c, cc, Btc.rbytes(33n, Nil{})) == Some{Bip32.Ext{v, d, fp, c, cc, Bip32.Public{Nil{}}}} : Maybe<&2, Bip32.Ext>}, hk)
    case Bip32.Public{Con{+b, +t}}:
      (+hb, +lt) = hk
      %MList.append_nil(&2, Nat, Con{b, t}) : {Bip32.rd.key(v, d, fp, c, cc, Btc.rbytes(33n, _)) == Some{Bip32.Ext{v, d, fp, c, cc, Bip32.Public{Con{b, t}}}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(33n, Btc.cat(Con{b, t}, Nil{})), G(List<&2, Nat>, Con{b, t}, Nil{}), b32.rb(33n, Con{b, t}, Nil{}, Equal.cong(Nat, Nat, z => 1n+z, Btc.len(t), 32n, lt))) :
        {Bip32.rd.key(v, d, fp, c, cc, _) == Some{Bip32.Ext{v, d, fp, c, cc, Bip32.Public{Con{b, t}}}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Maybe<&2, Bip32.Key>, Bip32.key.of(Con{b, t}), Some{Bip32.Public{Con{b, t}}}, b32.pub(b, t, hb)) :
        {Bip32.ext.of(v, d, fp, c, cc, _) == Some{Bip32.Ext{v, d, fp, c, cc, Bip32.Public{Con{b, t}}}} : Maybe<&2, Bip32.Ext>}
      {==}

def b32.ext(+e: Bip32.Ext, +h: Laws.ExtOk(e)) -> {Bip32.ext.read(Bip32.ext.octets(e)) == Some{e} : Maybe<&2, Bip32.Ext>}:
  match e:
    case Bip32.Ext{+v, +d, +fp, +c, +cc, +k}:
      (+hv, +h1) = h
      (+lf, +h2) = h1
      (+hc, +h3) = h2
      (+lc, +hk) = h3
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(4n, Btc.cat(Bip32.be4(v), Con{d, Btc.cat(fp, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k))))})), G(List<&2, Nat>, Bip32.be4(v), Con{d, Btc.cat(fp, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k))))}), b32.rb(4n, Bip32.be4(v), Con{d, Btc.cat(fp, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k))))}, b32.be_len(v))) :
        {Bip32.rd.version(_) == Some{Bip32.Ext{v, d, fp, c, cc, k}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Nat, Bip32.be.of(Bip32.be4(v)), v, b32.be_of(v, hv)) : {Bip32.rd.parent(_, d, Btc.rbytes(4n, Btc.cat(fp, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k)))))) == Some{Bip32.Ext{v, d, fp, c, cc, k}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(4n, Btc.cat(fp, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k))))), G(List<&2, Nat>, fp, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k)))), b32.rb(4n, fp, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k))), lf)) : {Bip32.rd.parent(v, d, _) == Some{Bip32.Ext{v, d, fp, c, cc, k}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(4n, Btc.cat(Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k)))), G(List<&2, Nat>, Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k))), b32.rb(4n, Bip32.be4(c), Btc.cat(cc, Bip32.key.octets(k)), b32.be_len(c))) :
        {Bip32.rd.child(v, d, fp, _) == Some{Bip32.Ext{v, d, fp, c, cc, k}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Nat, Bip32.be.of(Bip32.be4(c)), c, b32.be_of(c, hc)) : {Bip32.rd.chain(v, d, fp, _, Btc.rbytes(32n, Btc.cat(cc, Bip32.key.octets(k)))) == Some{Bip32.Ext{v, d, fp, c, cc, k}} : Maybe<&2, Bip32.Ext>}
      %Equal.sym(Maybe<&2, Btc.Got<List<&2, Nat>>>, Btc.rbytes(32n, Btc.cat(cc, Bip32.key.octets(k))), G(List<&2, Nat>, cc, Bip32.key.octets(k)), b32.rb(32n, cc, Bip32.key.octets(k), lc)) :
        {Bip32.rd.chain(v, d, fp, c, _) == Some{Bip32.Ext{v, d, fp, c, cc, k}} : Maybe<&2, Bip32.Ext>}
      b32.key(v, d, fp, c, cc, k, hk)

def Laws.ext_roundtrip(e, h):
  b32.ext(e, h)


def b32.ait(c: Bool, +r: Bool, +e: {List.all.if(u => r, c) == True{} : Bool}) -> Laws.Both({c == True{} : Bool}, {r == True{} : Bool}):
  match c:
    case True{}:
      ({==}, e)
    case False{}:
      Empty.absurd(Laws.Both({False{} == True{} : Bool}, {r == True{} : Bool}), no(e))

def b32.nosl(c: Nat) -> Bool:
  Bool.not(Nat.is_eq(c, 47n))

def b32.b256(c: Nat) -> Bool:
  Nat.is_lt(c, 256n)

def b32.dig(d: Nat) -> Bool:
  Nat.is_lt(d, 10n)

def b32.dig_all(f: Nat, stop: Bool, +n: Nat) -> {List.all(~&2, ~Nat, ~b32.dig, Bip32.digits(f, stop, n)) == True{} : Bool}:
  match f stop:
    case 0n _:
      {==}
    case 1n+g True{}:
      {==}
    case 1n+g False{}:
      +q = Nat.div(n, 10n)
      %Equal.sym(Bool, Nat.is_lt(Nat.mod(n, 10n), 10n), True{}, MNat.mod_lt(n, 9n)) :
        {List.all.if(u => List.all(~&2, ~Nat, ~b32.dig, Bip32.digits(g, Nat.is_eq(q, 0n), q)), _) == True{} : Bool}
      b32.dig_all(g, Nat.is_eq(q, 0n), q)

def b32.asc_b256(+ds: List<&2, Nat>, +h: {List.all(~&2, ~Nat, ~b32.dig, ds) == True{} : Bool}) -> {List.all(~&2, ~Nat, ~b32.b256, Bip32.ascii(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      +a = b32.ait(Nat.is_lt(d, 10n), List.all(~&2, ~Nat, ~b32.dig, t), h)
      +hd = both_l({Nat.is_lt(d, 10n) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.dig, t) == True{} : Bool}, a)
      +ht = both_r({Nat.is_lt(d, 10n) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.dig, t) == True{} : Bool}, a)
      %Equal.sym(Bool, Nat.is_lt(d, 208n), True{}, MNat.lt_trans(d, 10n, 208n, hd, {==})) :
        {List.all.if(u => List.all(~&2, ~Nat, ~b32.b256, Bip32.ascii(t)), _) == True{} : Bool}
      b32.asc_b256(t, ht)

def b32.asc_nosl(+ds: List<&2, Nat>) -> {List.all(~&2, ~Nat, ~b32.nosl, Bip32.ascii(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      b32.asc_nosl(t)

def b32.asc_digits(+ds: List<&2, Nat>, +h: {List.all(~&2, ~Nat, ~b32.dig, ds) == True{} : Bool}) -> {Bip32.all_digits(Bip32.ascii(ds)) == True{} : Bool}:
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +t}:
      +a = b32.ait(Nat.is_lt(d, 10n), List.all(~&2, ~Nat, ~b32.dig, t), h)
      +hd = both_l({Nat.is_lt(d, 10n) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.dig, t) == True{} : Bool}, a)
      +ht = both_r({Nat.is_lt(d, 10n) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.dig, t) == True{} : Bool}, a)
      %Equal.sym(Bool, Nat.is_lt(d, 10n), True{}, hd) : {Bool.and(_, Bip32.all_digits(Bip32.ascii(t))) == True{} : Bool}
      b32.asc_digits(t, ht)

def b32.below_all(+xs: List<&2, Nat>, +h: {List.all(~&2, ~Nat, ~b32.b256, xs) == True{} : Bool}) -> Below(256n, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +t}:
      +a = b32.ait(Nat.is_lt(x, 256n), List.all(~&2, ~Nat, ~b32.b256, t), h)
      (both_l({Nat.is_lt(x, 256n) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.b256, t) == True{} : Bool}, a),
        b32.below_all(t, both_r({Nat.is_lt(x, 256n) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.b256, t) == True{} : Bool}, a)))

def b32.q_lt(+n: Nat, +hq: {Nat.is_eq(Nat.div(n, 10n), 0n) == False{} : Bool}) -> MNat.lt(Nat.div(n, 10n), n):
  +q = Nat.div(n, 10n)
  +r = Nat.mod(n, 10n)
  +y = Nat.mul(9n, q)
  +h0 = MNat.lt_of_lt_of_le(0n, q, y, MNat.pos_of_ne_zero(q, hq), MNat.le_add_right(q, Nat.mul(8n, q)))
  +h1 = lt_rw(Nat.add(q, 0n), q, Nat.add(q, y), MNat.add_zero(q), MNat.add_lt_add_left(0n, y, q, h0))
  +h2 = MNat.lt_of_lt_of_le(q, Nat.add(q, y), Nat.add(Nat.add(q, y), r), h1, MNat.le_add_right(Nat.add(q, y), r))
  +e = Equal.trans(Nat, Nat.add(Nat.add(q, y), r), Nat.add(Nat.mul(q, 10n), r), n,
    Equal.cong(Nat, Nat, z => Nat.add(z, r), Nat.mul(10n, q), Nat.mul(q, 10n), MNat.mul_comm(10n, q)), MNat.div_mod_eq(n, 9n))
  lt_rw_r(q, Nat.add(Nat.add(q, y), r), n, e, h2)

def b32.vd(b: Bool, +g: Nat, +n: Nat, +eb: {Nat.is_eq(Nat.div(n, 10n), 0n) == b : Bool}, +h: MNat.lt(n, 2n+g),
  ih: @n2:Nat -> MNat.lt(n2, 1n+g) -> {Bip32.value(Bip32.ascii(Bip32.digits(1n+g, False{}, n2))) == n2 : Nat}) ->
  {Bip32.value(Bip32.ascii(Bip32.digits(2n+g, False{}, n))) == n : Nat}:
  match b:
    case True{}:
      +q = Nat.div(n, 10n)
      +r = Nat.mod(n, 10n)
      +dm = MNat.div_mod_eq(n, 9n)
      +eq = MNat.eq_of_is_eq(q, 0n, eb)
      +er = Equal.trans(Nat, r, Nat.add(Nat.mul(q, 10n), r), n, Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(z, 10n), r), 0n, q, Equal.sym(Nat, q, 0n, eq)), dm)
      %Equal.sym(Bool, Nat.is_eq(q, 0n), True{}, eb) : {Bip32.value(Bip32.ascii(Con{r, Bip32.digits(1n+g, _, q)})) == n : Nat}
      %Equal.sym(Nat, Nat.sub(r, 0n), r, MNat.sub_zero(r)) : {Nat.add(_, 0n) == n : Nat}
      %Equal.sym(Nat, Nat.add(r, 0n), r, MNat.add_zero(r)) : {_ == n : Nat}
      er
    case False{}:
      +q = Nat.div(n, 10n)
      +r = Nat.mod(n, 10n)
      +dm = MNat.div_mod_eq(n, 9n)
      +hq = b32.q_lt(n, eb)
      +hq2 = MNat.lt_of_lt_of_le(q, n, 1n+g, hq, MNat.le_of_lt_succ(n, 1n+g, h))
      %Equal.sym(Bool, Nat.is_eq(q, 0n), False{}, eb) : {Bip32.value(Bip32.ascii(Con{r, Bip32.digits(1n+g, _, q)})) == n : Nat}
      %Equal.sym(Nat, Nat.sub(r, 0n), r, MNat.sub_zero(r)) : {Nat.add(_, Nat.mul(10n, Bip32.value(Bip32.ascii(Bip32.digits(1n+g, False{}, q))))) == n : Nat}
      %Equal.sym(Nat, Bip32.value(Bip32.ascii(Bip32.digits(1n+g, False{}, q))), q, ih(q, hq2)) : {Nat.add(r, Nat.mul(10n, _)) == n : Nat}
      %MNat.mul_comm(q, 10n) : {Nat.add(r, _) == n : Nat}
      %MNat.add_comm(Nat.mul(q, 10n), r) : {_ == n : Nat}
      dm

def b32.val_dig(g: Nat, +n: Nat, +h: MNat.lt(n, 1n+g)) -> {Bip32.value(Bip32.ascii(Bip32.digits(1n+g, False{}, n))) == n : Nat}:
  match g n:
    case 0n 0n:
      {==}
    case 0n 1n+k:
      Empty.absurd({Bip32.value(Bip32.ascii(Bip32.digits(1n, False{}, 1n+k))) == 1n+k : Nat}, MNat.lt_zero(k, h))
    case 1n+(+j) _:
      b32.vd(Nat.is_eq(Nat.div(n, 10n), 0n), j, n, {==}, h, +n2 => +h2 => b32.val_dig(j, n2, h2))


def b32.pre(+a: List<&2, Nat>, k: Bip32.Cut) -> Bip32.Cut:
  match k:
    case Bip32.Cut{+w, +ws}:
      Bip32.Cut{Btc.cat(a, w), ws}

def b32.pre_nil(+k: Bip32.Cut) -> {b32.pre(Nil{}, k) == k : Bip32.Cut}:
  match k:
    case Bip32.Cut{+w, +ws}:
      {==}

def b32.step_pre(+x: Nat, +t: List<&2, Nat>, +k: Bip32.Cut) -> {Bip32.cut.step(False{}, x, b32.pre(t, k)) == b32.pre(Con{x, t}, k) : Bip32.Cut}:
  match k:
    case Bip32.Cut{+w, +ws}:
      {==}

def b32.not_true(b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no(h))
    case False{}:
      {==}

def b32.cut_app(+a: List<&2, Nat>, +r: List<&2, Nat>, +na: {List.all(~&2, ~Nat, ~b32.nosl, a) == True{} : Bool}) -> {Bip32.cut(Btc.cat(a, r)) == b32.pre(a, Bip32.cut(r)) : Bip32.Cut}:
  match a:
    case Nil{}:
      Equal.sym(Bip32.Cut, b32.pre(Nil{}, Bip32.cut(r)), Bip32.cut(r), b32.pre_nil(Bip32.cut(r)))
    case Con{+x, +t}:
      +s = b32.ait(Bool.not(Nat.is_eq(x, 47n)), List.all(~&2, ~Nat, ~b32.nosl, t), na)
      +hx = b32.not_true(Nat.is_eq(x, 47n), both_l({Bool.not(Nat.is_eq(x, 47n)) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.nosl, t) == True{} : Bool}, s))
      +ht = both_r({Bool.not(Nat.is_eq(x, 47n)) == True{} : Bool}, {List.all(~&2, ~Nat, ~b32.nosl, t) == True{} : Bool}, s)
      %Equal.sym(Bool, Nat.is_eq(x, 47n), False{}, hx) : {Bip32.cut.step(_, x, Bip32.cut(Btc.cat(t, r))) == b32.pre(Con{x, t}, Bip32.cut(r)) : Bip32.Cut}
      %Equal.sym(Bip32.Cut, Bip32.cut(Btc.cat(t, r)), b32.pre(t, Bip32.cut(r)), b32.cut_app(t, r, ht)) : {Bip32.cut.step(False{}, x, _) == b32.pre(Con{x, t}, Bip32.cut(r)) : Bip32.Cut}
      b32.step_pre(x, t, Bip32.cut(r))

def b32.mark_nosl(h: Bool) -> {List.all(~&2, ~Nat, ~b32.nosl, Bip32.mark(h)) == True{} : Bool}:
  match h:
    case True{}:
      {==}
    case False{}:
      {==}

def b32.mark_b256(h: Bool) -> {List.all(~&2, ~Nat, ~b32.b256, Bip32.mark(h)) == True{} : Bool}:
  match h:
    case True{}:
      {==}
    case False{}:
      {==}

def b32.both_all(-f: Nat -> Bool, +x: Bool, +y: Bool, +hx: {x == True{} : Bool}, +hy: {y == True{} : Bool}) -> {Bool.and(x, y) == True{} : Bool}:
  %Equal.sym(Bool, x, True{}, hx) : {Bool.and(_, y) == True{} : Bool}
  hy

def b32.seg_nosl(+s: Bip32.Step) -> {List.all(~&2, ~Nat, ~b32.nosl, Bip32.segment(s)) == True{} : Bool}:
  match s:
    case Bip32.Step{+i, +h}:
      +A = Bip32.ascii(Bip32.digits(1n+i, False{}, i))
      %MList.all_append_sym(~&2, ~Nat, ~b32.nosl, List.reverse(&2, Nat, A), Bip32.mark(h)) : {_ == True{} : Bool}
      %MList.all_reverse_sym(~&2, ~Nat, ~b32.nosl, A) : {Bool.and(_, List.all(~&2, ~Nat, ~b32.nosl, Bip32.mark(h))) == True{} : Bool}
      %Equal.sym(Bool, List.all(~&2, ~Nat, ~b32.nosl, A), True{}, b32.asc_nosl(Bip32.digits(1n+i, False{}, i))) : {Bool.and(_, List.all(~&2, ~Nat, ~b32.nosl, Bip32.mark(h))) == True{} : Bool}
      b32.mark_nosl(h)

def b32.seg_b256(+s: Bip32.Step) -> {List.all(~&2, ~Nat, ~b32.b256, Bip32.segment(s)) == True{} : Bool}:
  match s:
    case Bip32.Step{+i, +h}:
      +A = Bip32.ascii(Bip32.digits(1n+i, False{}, i))
      %MList.all_append_sym(~&2, ~Nat, ~b32.b256, List.reverse(&2, Nat, A), Bip32.mark(h)) : {_ == True{} : Bool}
      %MList.all_reverse_sym(~&2, ~Nat, ~b32.b256, A) : {Bool.and(_, List.all(~&2, ~Nat, ~b32.b256, Bip32.mark(h))) == True{} : Bool}
      %Equal.sym(Bool, List.all(~&2, ~Nat, ~b32.b256, A), True{}, b32.asc_b256(Bip32.digits(1n+i, False{}, i), b32.dig_all(1n+i, False{}, i))) :
        {Bool.and(_, List.all(~&2, ~Nat, ~b32.b256, Bip32.mark(h))) == True{} : Bool}
      b32.mark_b256(h)

def b32.segs(p: List<&2, Bip32.Step>) -> List<&2, List<&2, Nat>>:
  match p:
    case Nil{}:
      Nil{}
    case Con{+s, t}:
      Con{Bip32.segment(s), b32.segs(t)}

def b32.cut_steps(+p: List<&2, Bip32.Step>) -> {Bip32.cut(Bip32.steps(p)) == Bip32.Cut{Nil{}, b32.segs(p)} : Bip32.Cut}:
  match p:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      +g = Bip32.segment(s)
      %Equal.sym(Bip32.Cut, Bip32.cut(Btc.cat(g, Bip32.steps(t))), b32.pre(g, Bip32.cut(Bip32.steps(t))), b32.cut_app(g, Bip32.steps(t), b32.seg_nosl(s))) :
        {Bip32.cut.step(True{}, 47n, _) == Bip32.Cut{Nil{}, Con{g, b32.segs(t)}} : Bip32.Cut}
      %Equal.sym(Bip32.Cut, Bip32.cut(Bip32.steps(t)), Bip32.Cut{Nil{}, b32.segs(t)}, b32.cut_steps(t)) :
        {Bip32.cut.step(True{}, 47n, b32.pre(g, _)) == Bip32.Cut{Nil{}, Con{g, b32.segs(t)}} : Bip32.Cut}
      %MList.append_nil_sym(&2, Nat, g) : {Bip32.Cut{Nil{}, Con{_, b32.segs(t)}} == Bip32.Cut{Nil{}, Con{g, b32.segs(t)}} : Bip32.Cut}
      {==}

def b32.num.r(h: Bool, +ds: List<&2, Nat>, +i: Nat, +ed: {Bip32.all_digits(ds) == True{} : Bool},
  +ne: {Nat.is_eq(Btc.len(ds), 0n) == False{} : Bool}, +hi: MNat.lt(i, 2147483648n)) ->
  {Bool.pick(Maybe<&2, Bip32.Step>, Bool.and(Bool.not(Nat.is_eq(Btc.len(ds), 0n)), Bool.and(Bip32.all_digits(ds), Nat.is_lt(i, 2147483648n))), Some{Bip32.Step{i, h}}, None{}) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}:
  %Equal.sym(Bool, Nat.is_eq(Btc.len(ds), 0n), False{}, ne) : {Bool.pick(Maybe<&2, Bip32.Step>, Bool.and(Bool.not(_), Bool.and(Bip32.all_digits(ds), Nat.is_lt(i, 2147483648n))), Some{Bip32.Step{i, h}}, None{}) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}
  %Equal.sym(Bool, Bip32.all_digits(ds), True{}, ed) : {Bool.pick(Maybe<&2, Bip32.Step>, Bool.and(True{}, Bool.and(_, Nat.is_lt(i, 2147483648n))), Some{Bip32.Step{i, h}}, None{}) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}
  %Equal.sym(Bool, Nat.is_lt(i, 2147483648n), True{}, hi) : {Bool.pick(Maybe<&2, Bip32.Step>, Bool.and(True{}, Bool.and(True{}, _)), Some{Bip32.Step{i, h}}, None{}) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}
  {==}

def b32.num(h: Bool, +ds: List<&2, Nat>, +i: Nat, +ev: {Bip32.value(ds) == i : Nat}, +ed: {Bip32.all_digits(ds) == True{} : Bool},
  +ne: {Nat.is_eq(Btc.len(ds), 0n) == False{} : Bool}, +hi: MNat.lt(i, 2147483648n)) -> {Bip32.number(h, ds) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}:
  +e1 = Equal.cong(Nat, Maybe<&2, Bip32.Step>, z => Bool.pick(Maybe<&2, Bip32.Step>, Bool.and(Bool.not(Nat.is_eq(Btc.len(ds), 0n)), Bool.and(Bip32.all_digits(ds), Nat.is_lt(z, 2147483648n))), Some{Bip32.Step{z, h}}, None{}),
    Bip32.value(ds), i, ev)
  Equal.trans(Maybe<&2, Bip32.Step>, Bip32.number(h, ds), Bool.pick(Maybe<&2, Bip32.Step>, Bool.and(Bool.not(Nat.is_eq(Btc.len(ds), 0n)), Bool.and(Bip32.all_digits(ds), Nat.is_lt(i, 2147483648n))), Some{Bip32.Step{i, h}}, None{}), Some{Bip32.Step{i, h}},
    e1, b32.num.r(h, ds, i, ed, ne, hi))


def b32.step_m(h: Bool, +i: Nat, +hi: MNat.lt(i, 2147483648n)) ->
  {Bip32.step.rev(Btc.cat(List.reverse(&2, Nat, Bip32.mark(h)), Bip32.ascii(Bip32.digits(1n+i, False{}, i)))) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}:
  match h:
    case True{}:
      b32.num(True{}, Bip32.ascii(Bip32.digits(1n+i, False{}, i)), i, b32.val_dig(i, i, MNat.lt_succ_self(i)), b32.asc_digits(Bip32.digits(1n+i, False{}, i), b32.dig_all(1n+i, False{}, i)), {==}, hi)
    case False{}:
      b32.num(False{}, Bip32.ascii(Bip32.digits(1n+i, False{}, i)), i, b32.val_dig(i, i, MNat.lt_succ_self(i)), b32.asc_digits(Bip32.digits(1n+i, False{}, i), b32.dig_all(1n+i, False{}, i)), {==}, hi)

def b32.step_seg(+i: Nat, +h: Bool, +hi: MNat.lt(i, 2147483648n)) -> {Bip32.step.of(Bip32.segment(Bip32.Step{i, h})) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}:
  +R = List.reverse(&2, Nat, Bip32.ascii(Bip32.digits(1n+i, False{}, i)))
  %MList.reverse_append_sym(&2, Nat, R, Bip32.mark(h)) : {Bip32.step.rev(_) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}
  %MList.reverse_reverse_sym(&2, Nat, Bip32.ascii(Bip32.digits(1n+i, False{}, i))) : {Bip32.step.rev(Btc.cat(List.reverse(&2, Nat, Bip32.mark(h)), _)) == Some{Bip32.Step{i, h}} : Maybe<&2, Bip32.Step>}
  b32.step_m(h, i, hi)

def b32.steps_of(+p: List<&2, Bip32.Step>, +hp: Laws.Indices(p)) -> {Bip32.steps.of(b32.segs(p)) == Some{p} : Maybe<&2, List<&2, Bip32.Step>>}:
  match p:
    case Nil{}:
      {==}
    case Con{Bip32.Step{+i, +h}, +t}:
      (+hi, +ht) = hp
      %Equal.sym(Maybe<&2, Bip32.Step>, Bip32.step.of(Bip32.segment(Bip32.Step{i, h})), Some{Bip32.Step{i, h}}, b32.step_seg(i, h, hi)) :
        {Bip32.steps.cons(_, Bip32.steps.of(b32.segs(t))) == Some{Con{Bip32.Step{i, h}, t}} : Maybe<&2, List<&2, Bip32.Step>>}
      %Equal.sym(Maybe<&2, List<&2, Bip32.Step>>, Bip32.steps.of(b32.segs(t)), Some{t}, b32.steps_of(t, ht)) :
        {Bip32.steps.cons(Some{Bip32.Step{i, h}}, _) == Some{Con{Bip32.Step{i, h}, t}} : Maybe<&2, List<&2, Bip32.Step>>}
      {==}

def b32.below_steps(+p: List<&2, Bip32.Step>) -> Below(256n, Bip32.steps(p)):
  match p:
    case Nil{}:
      Unit{}
    case Con{+s, +t}:
      ({==}, below_cat(Bip32.segment(s), Bip32.steps(t), b32.below_all(Bip32.segment(s), b32.seg_b256(s)), b32.below_steps(t)))

def b32.path(+p: List<&2, Bip32.Step>, +hp: Laws.Indices(p)) -> {Bip32.path.read(Bip32.path.show(p)) == Some{p} : Maybe<&2, List<&2, Bip32.Step>>}:
  +X = Bip32.path.octets(p)
  +bx : Below(256n, X) = ({==}, b32.below_steps(p))
  %Equal.sym(List<&2, Nat>, B58.octets(B58.chars(X)), X, B58P.octets_chars(X, all_of(X, bx))) : {Bip32.path.read.octets(_) == Some{p} : Maybe<&2, List<&2, Bip32.Step>>}
  %Equal.sym(Bip32.Cut, Bip32.cut(Bip32.steps(p)), Bip32.Cut{Nil{}, b32.segs(p)}, b32.cut_steps(p)) : {Bip32.path.cut(_) == Some{p} : Maybe<&2, List<&2, Bip32.Step>>}
  b32.steps_of(p, hp)

def Laws.path_roundtrip(p, h):
  b32.path(p, h)
