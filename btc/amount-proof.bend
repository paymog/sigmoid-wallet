import Base
import ../amount-word.bend as W
import ../amount-word-proof.bend as P
import ../amount-math.bend as M
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ../amount-display-proof.bend as Display
import ../amount-proof.bend as D
import ./intent.bend as Intent

def satoshis(+s: Tx.Sats) -> Nat:
  Tx.Sats{hi, lo} = s
  Nat.add(lo, P.scale(32n, hi))

def halves.u32(+hi: U32, +lo: U32) ->
  {Int.U64.to_nat(W.halves.u32(hi, lo)) == satoshis(Tx.Sats{U32.to_nat(hi), U32.to_nat(lo)}) : Nat}:
  match hi lo:
    case U32{+high} U32{+low}:
      P.join.scaled(32n, 32n, low, high)

def halves(+hi: Nat, +lo: Nat, hh: N.lt(hi, L.pow2(32n)), hl: N.lt(lo, L.pow2(32n))) ->
  {Int.U64.to_nat(W.halves(hi, lo)) == satoshis(Tx.Sats{hi, lo}) : Nat}:
  %L.u32_to_from_nat(hi, hh) : {Int.U64.to_nat(W.halves(hi, lo)) == satoshis(Tx.Sats{_, lo}) : Nat}
  %L.u32_to_from_nat(lo, hl) : {Int.U64.to_nat(W.halves(hi, lo)) == satoshis(Tx.Sats{U32.to_nat(U32.from_nat(hi)), _}) : Nat}
  halves.u32(U32.from_nat(hi), U32.from_nat(lo))

def rle.cons(+b: Nat, +v: Nat, +tail: M.Octets, +m: Maybe<&2, Tx.Got<Nat>>,
    eq: {m == Some{Tx.Got{v, tail}} : Maybe<&2, Tx.Got<Nat>>}) ->
  {Tx.rle.cons(b, m) == Some{Tx.Got{Nat.add(b, Nat.mul(256n, v)), tail}} : Maybe<&2, Tx.Got<Nat>>}:
  %Equal.sym(Maybe<&2, Tx.Got<Nat>>, m, Some{Tx.Got{v, tail}}, eq) :
    {Tx.rle.cons(b, _) == Some{Tx.Got{Nat.add(b, Nat.mul(256n, v)), tail}} : Maybe<&2, Tx.Got<Nat>>}
  %N.mul_comm(v, 256n) : {Tx.rle.cons(b, Some{Tx.Got{v, tail}}) == Some{Tx.Got{Nat.add(b, _), tail}} : Maybe<&2, Tx.Got<Nat>>}
  {==}

def rle(+prefix: M.Octets, +tail: M.Octets) ->
  {Tx.rle(List.length(&2, Nat, prefix), Tx.cat(prefix, tail)) == Some{Tx.Got{M.little(prefix, 256n), tail}} : Maybe<&2, Tx.Got<Nat>>}:
  match prefix:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      rle.cons(b, M.little(rest, 256n), tail, Tx.rle(List.length(&2, Nat, rest), Tx.cat(rest, tail)), rle(rest, tail))

def rle4(+prefix: M.Octets, +tail: M.Octets, length: {List.length(&2, Nat, prefix) == 4n : Nat}) ->
  {Tx.rle(4n, Tx.cat(prefix, tail)) == Some{Tx.Got{M.little(prefix, 256n), tail}} : Maybe<&2, Tx.Got<Nat>>}:
  %length : {Tx.rle(_, Tx.cat(prefix, tail)) == Some{Tx.Got{M.little(prefix, 256n), tail}} : Maybe<&2, Tx.Got<Nat>>}
  rle(prefix, tail)

def rtxout.script(+lo: Nat, +hi: Nat, +bs: M.Octets, +script: M.Octets, +tail: M.Octets,
    e: {Tx.rvarbytes(bs) == Some{Tx.Got{script, tail}} : Maybe<&2, Tx.Got<M.Octets>>}) ->
  {Tx.then(M.Octets, Tx.TxOut, Tx.rvarbytes(bs), s => t => Tx.give(Tx.TxOut, Tx.TxOut{Tx.Sats{hi, lo}, s}, t)) ==
    Some{Tx.Got{Tx.TxOut{Tx.Sats{hi, lo}, script}, tail}} : Maybe<&2, Tx.Got<Tx.TxOut>>}:
  %Equal.sym(Maybe<&2, Tx.Got<M.Octets>>, Tx.rvarbytes(bs), Some{Tx.Got{script, tail}}, e) :
    {Tx.then(M.Octets, Tx.TxOut, _, s => t => Tx.give(Tx.TxOut, Tx.TxOut{Tx.Sats{hi, lo}, s}, t)) ==
      Some{Tx.Got{Tx.TxOut{Tx.Sats{hi, lo}, script}, tail}} : Maybe<&2, Tx.Got<Tx.TxOut>>}
  {==}

def rtxout.high(+lo: Nat, +hi: M.Octets, +bs: M.Octets, +script: M.Octets, +tail: M.Octets, width: {List.length(&2, Nat, hi) == 4n : Nat},
    e: {Tx.rvarbytes(bs) == Some{Tx.Got{script, tail}} : Maybe<&2, Tx.Got<M.Octets>>}) ->
  {Tx.then(Nat, Tx.TxOut, Tx.rle(4n, Tx.cat(hi, bs)), v => r =>
    Tx.then(M.Octets, Tx.TxOut, Tx.rvarbytes(r), s => t => Tx.give(Tx.TxOut, Tx.TxOut{Tx.Sats{v, lo}, s}, t))) ==
    Some{Tx.Got{Tx.TxOut{Tx.Sats{M.little(hi, 256n), lo}, script}, tail}} : Maybe<&2, Tx.Got<Tx.TxOut>>}:
  +high = M.little(hi, 256n)
  %Equal.sym(Maybe<&2, Tx.Got<Nat>>, Tx.rle(4n, Tx.cat(hi, bs)), Some{Tx.Got{high, bs}}, rle4(hi, bs, width)) :
    {Tx.then(Nat, Tx.TxOut, _, v => r =>
      Tx.then(M.Octets, Tx.TxOut, Tx.rvarbytes(r), s => t => Tx.give(Tx.TxOut, Tx.TxOut{Tx.Sats{v, lo}, s}, t))) ==
      Some{Tx.Got{Tx.TxOut{Tx.Sats{high, lo}, script}, tail}} : Maybe<&2, Tx.Got<Tx.TxOut>>}
  rtxout.script(lo, high, bs, script, tail, e)

def rtxout(+lo: M.Octets, +hi: M.Octets, +bs: M.Octets, +script: M.Octets, +tail: M.Octets,
    low_width: {List.length(&2, Nat, lo) == 4n : Nat}, high_width: {List.length(&2, Nat, hi) == 4n : Nat},
    e: {Tx.rvarbytes(bs) == Some{Tx.Got{script, tail}} : Maybe<&2, Tx.Got<M.Octets>>}) ->
  {Tx.rtxout(Tx.cat(lo, Tx.cat(hi, bs))) ==
    Some{Tx.Got{Tx.TxOut{Tx.Sats{M.little(hi, 256n), M.little(lo, 256n)}, script}, tail}} : Maybe<&2, Tx.Got<Tx.TxOut>>}:
  +middle = Tx.cat(hi, bs)
  +low = M.little(lo, 256n)
  %Equal.sym(Maybe<&2, Tx.Got<Nat>>, Tx.rle(4n, Tx.cat(lo, middle)), Some{Tx.Got{low, middle}}, rle4(lo, middle, low_width)) :
    {Tx.then(Nat, Tx.TxOut, _, v => r =>
      Tx.then(Nat, Tx.TxOut, Tx.rle(4n, r), h => r2 =>
        Tx.then(M.Octets, Tx.TxOut, Tx.rvarbytes(r2), s => t => Tx.give(Tx.TxOut, Tx.TxOut{Tx.Sats{h, v}, s}, t)))) ==
      Some{Tx.Got{Tx.TxOut{Tx.Sats{M.little(hi, 256n), low}, script}, tail}} : Maybe<&2, Tx.Got<Tx.TxOut>>}
  rtxout.high(low, hi, bs, script, tail, high_width, e)

def width.bound(+v: Nat, +n: Nat, +m: Nat, e: {n == m : Nat}, h: N.lt(v, L.pow2(n))) -> N.lt(v, L.pow2(m)):
  %e : N.lt(v, L.pow2(_))
  h

def read4.fits(+bs: M.Octets, width: {List.length(&2, Nat, bs) == 4n : Nat}, h: M.bounded(bs, 256n)) ->
  N.lt(M.little(bs, 256n), L.pow2(32n)):
  +n = List.length(&2, Nat, bs)
  width.bound(M.little(bs, 256n), W.width(n), 32n,
    Equal.cong(Nat, Nat, k => W.width(k), n, 4n, width), P.from_le.bound(bs, h))

def wire_amount(+lo: M.Octets, +hi: M.Octets,
    lw: {List.length(&2, Nat, lo) == 4n : Nat}, hw: {List.length(&2, Nat, hi) == 4n : Nat},
    lb: M.bounded(lo, 256n), hb: M.bounded(hi, 256n)) ->
  {Int.U64.to_nat(Intent.amount(Tx.Sats{M.little(hi, 256n), M.little(lo, 256n)})) ==
    satoshis(Tx.Sats{M.little(hi, 256n), M.little(lo, 256n)}) : Nat}:
  halves(M.little(hi, 256n), M.little(lo, 256n), read4.fits(hi, hw, hb), read4.fits(lo, lw, lb))

def amount_display(+lo: M.Octets, +hi: M.Octets,
    lw: {List.length(&2, Nat, lo) == 4n : Nat}, hw: {List.length(&2, Nat, hi) == 4n : Nat},
    lb: M.bounded(lo, 256n), hb: M.bounded(hi, 256n)) ->
  {D.value(W.show(Intent.amount(Tx.Sats{M.little(hi, 256n), M.little(lo, 256n)}))) ==
    Some{satoshis(Tx.Sats{M.little(hi, 256n), M.little(lo, 256n)})} : Maybe<&2, Nat>}:
  +word = Intent.amount(Tx.Sats{M.little(hi, 256n), M.little(lo, 256n)})
  %wire_amount(lo, hi, lw, hw, lb, hb) : {D.value(W.show(word)) == Some{_} : Maybe<&2, Nat>}
  Display.show(word)
