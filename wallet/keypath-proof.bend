import Base
import ./keypath.bend as K
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../bitcoin/LAWS.bend as L
import ../bitcoin/PROOF.bend as R
import bend-mathlib@0.8.0.0/nat.bend as N

def BasePath() -> Data:
  List<&2, Bip.Step>

def fits(base: BasePath) -> Data:
  match base:
    case Nil{}:
      Unit
    case Con{Bip.Step{+n, +hard}, rest}:
      L.Both(L.W32(Bip.child.number(hard, n)), fits(rest))

def suffix(b: Nat, i: Nat) -> K.Octets:
  Tx.cat(Tx.le(4n, b), Tx.le(4n, i))

def size(+base: BasePath, +b: Nat, +i: Nat) -> {Tx.len(Tx.cat(K.steps(base), suffix(b, i))) == Nat.mul(2n+List.length(&2, Bip.Step, base), 4n) : Nat}:
  match base:
    case Nil{}:
      {==}
    case Con{Bip.Step{n, hard}, +rest}:
      +k : Nat = 2n+List.length(&2, Bip.Step, rest)
      %Equal.sym(Nat, Nat.mul(1n+k, 4n), Nat.add(Nat.mul(k, 4n), 4n), N.succ_mul(k, 4n)) : {4n+Tx.len(Tx.cat(K.steps(rest), suffix(b, i))) == _ : Nat}
      %N.add_comm(4n, Nat.mul(k, 4n)) : {4n+Tx.len(Tx.cat(K.steps(rest), suffix(b, i))) == _ : Nat}
      %size(rest, b, i) : {4n+Tx.len(Tx.cat(K.steps(rest), suffix(b, i))) == 4n+_ : Nat}
      {==}

def read_steps(+base: BasePath, +b: Nat, +i: Nat, +valid: fits(base), +hb: L.W32(b), +hi: L.W32(i)) -> {P.steps(2n+List.length(&2, Bip.Step, base), Tx.cat(K.steps(base), suffix(b, i))) == Tx.cat(K.numbers(base), [b, i]) : K.Octets}:
  match base:
    case Nil{}:
      %Equal.sym(Maybe<&2, Tx.Got<Nat>>, Tx.rle(4n, suffix(b, i)), R.G(Nat, b, Tx.le(4n, i)), R.rt_le(4n, b, Tx.le(4n, i), R.fits_lt(4n, b, hb))) : {P.step.of(_, r => P.steps(1n, r)) == [b, i] : K.Octets}
      %Equal.sym(Maybe<&2, Tx.Got<Nat>>, Tx.rle(4n, Tx.le(4n, i)), R.G(Nat, i, []), R.rt_le_end(i, hi)) : {b <> P.step.of(_, r => P.steps(0n, r)) == [b, i] : K.Octets}
      {==}
    case Con{Bip.Step{+n, +hard}, +rest}:
      (+head, +tail) = valid
      +v = Bip.child.number(hard, n)
      +bs = Tx.cat(K.steps(rest), suffix(b, i))
      +k : Nat = 2n+List.length(&2, Bip.Step, rest)
      %Equal.sym(Maybe<&2, Tx.Got<Nat>>, Tx.rle(4n, Tx.cat(Tx.le(4n, v), bs)), R.G(Nat, v, bs), R.rt_le(4n, v, bs, R.fits_lt(4n, v, head))) : {P.step.of(_, r => P.steps(k, r)) == v <> Tx.cat(K.numbers(rest), [b, i]) : K.Octets}
      %read_steps(rest, b, i, tail, hb, hi) : {v <> P.steps(k, bs) == v <> _ : K.Octets}
      {==}

law origin_roundtrip:
  for +fp: K.Octets
  for +base: BasePath
  for +b: Nat
  for +i: Nat
  for +width: {Tx.len(fp) == 4n : Nat}
  for +valid: fits(base)
  for +hb: L.W32(b)
  for +hi: L.W32(i)
  {P.origin.read(K.encode(fp, base, b, i)) == Some{P.Origin{fp, Tx.cat(K.numbers(base), [b, i])}} : Maybe<&2, P.Origin>}

def origin_roundtrip(fp, base, b, i, width, valid, hb, hi):
  +bs = Tx.cat(K.steps(base), suffix(b, i))
  +path = Tx.cat(K.numbers(base), [b, i])
  +k : Nat = 2n+List.length(&2, Bip.Step, base)
  %width : {P.origin.of(Tx.rbytes(_, Tx.cat(fp, bs))) == Some{P.Origin{fp, path}} : Maybe<&2, P.Origin>}
  %Equal.sym(Maybe<&2, Tx.Got<K.Octets>>, Tx.rbytes(Tx.len(fp), Tx.cat(fp, bs)), R.G(K.Octets, fp, bs), R.rt_bytes(fp, bs)) : {P.origin.of(_) == Some{P.Origin{fp, path}} : Maybe<&2, P.Origin>}
  %Equal.sym(Nat, Tx.len(bs), Nat.mul(k, 4n), size(base, b, i)) : {Some{P.Origin{fp, P.steps(Nat.div(_, 4n), bs)}} == Some{P.Origin{fp, path}} : Maybe<&2, P.Origin>}
  %N.mul_div_cancel_sym(k, 3n) : {Some{P.Origin{fp, P.steps(_, bs)}} == Some{P.Origin{fp, path}} : Maybe<&2, P.Origin>}
  %read_steps(base, b, i, valid, hb, hi) : {Some{P.Origin{fp, P.steps(k, bs)}} == Some{P.Origin{fp, _}} : Maybe<&2, P.Origin>}
  {==}
