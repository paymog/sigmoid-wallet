import Base
import ./amount-math.bend as M
import ./amount-proof.bend as D
import ./amount.bend as A
import ./amount-word.bend as W
import ./amount-word-proof.bend as P
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def octets.step(+n: Nat, +pair: W.Split<8n, W.width(n)>, +acc: M.Octets, +original: Word(W.width(1n+n)),
    eq: {P.join.pair(8n, W.width(n), pair) == original : Word(W.width(1n+n))},
    k: @hi: Word(W.width(n)) -> @bs: M.Octets -> M.bounded(bs, 256n) ->
      ({M.big(W.octets(n, hi, bs), 256n, 0n) == M.big(bs, 256n, Word.to_nat(W.width(n), hi)) : Nat} & M.bounded(W.octets(n, hi, bs), 256n)),
    valid: M.bounded(acc, 256n)) ->
  {M.big(W.octets.step(n, pair, acc, hi => bs => W.octets(n, hi, bs)), 256n, 0n) == M.big(acc, 256n, Word.to_nat(W.width(1n+n), original)) : Nat} &
  M.bounded(W.octets.step(n, pair, acc, hi => bs => W.octets(n, hi, bs)), 256n):
  W.Pieces{+lo, +hi} = pair
  +lo_nat = Word.to_nat(8n, lo)
  +hi_nat = Word.to_nat(W.width(n), hi)
  %eq : {M.big(W.octets(n, hi, lo_nat <> acc), 256n, 0n) == M.big(acc, 256n, Word.to_nat(W.width(1n+n), _)) : Nat} & M.bounded(W.octets(n, hi, lo_nat <> acc), 256n)
  %Equal.sym(Nat, Word.to_nat(W.width(1n+n), W.join(8n, W.width(n), lo, hi)), Nat.add(lo_nat, Nat.mul(256n, hi_nat)), P.join(8n, W.width(n), lo, hi)) :
    {M.big(W.octets(n, hi, lo_nat <> acc), 256n, 0n) == M.big(acc, 256n, _) : Nat} & M.bounded(W.octets(n, hi, lo_nat <> acc), 256n)
  %N.add_comm(Nat.mul(256n, hi_nat), lo_nat) : {M.big(W.octets(n, hi, lo_nat <> acc), 256n, 0n) == M.big(acc, 256n, _) : Nat} & M.bounded(W.octets(n, hi, lo_nat <> acc), 256n)
  k(hi, lo_nat <> acc, (L.word_to_nat_lt(8n, lo), valid))

def octets(+n: Nat, +w: Word(W.width(n)), +acc: M.Octets, valid: M.bounded(acc, 256n)) ->
  {M.big(W.octets(n, w, acc), 256n, 0n) == M.big(acc, 256n, Word.to_nat(W.width(n), w)) : Nat} & M.bounded(W.octets(n, w, acc), 256n):
  match n w:
    case 0n WNil{}:
      ({==}, valid)
    case 1n+ +p _:
      octets.step(p, W.split(8n, W.width(p), w), acc, w, P.split(8n, W.width(p), w),
        hi => bs => h => octets(p, hi, bs, h), valid)

def show.step(+w: Word(64n), proof: {M.big(W.octets(8n, w, []), 256n, 0n) == Word.to_nat(64n, w) : Nat} & M.bounded(W.octets(8n, w, []), 256n)) ->
  {D.value(A.decimal(W.octets(8n, w, []))) == Some{Word.to_nat(64n, w)} : Maybe<&2, Nat>}:
  (eq, valid) = proof
  %eq : {D.value(A.decimal(W.octets(8n, w, []))) == Some{_} : Maybe<&2, Nat>}
  D.decimal(W.octets(8n, w, []), valid)

def show(+a: Int.U64) -> {D.value(W.show(a)) == Some{Int.U64.to_nat(a)} : Maybe<&2, Nat>}:
  Int.U64{+w} = a
  show.step(w, octets(8n, w, [], Unit{}))

def canonical(a: Int.U64) -> D.canonical(W.show(a)):
  Int.U64{w} = a
  D.decimal.canonical(W.octets(8n, w, []))
