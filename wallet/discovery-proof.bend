import Base
import ./cursor.bend as C
import ./gap.bend as G
import ./gap-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def last(state: G.Progress) -> Nat:
  G.Progress{_, n} = state
  n

def count(state: G.Progress) -> Nat:
  G.Progress{n, _} = state
  n

def floor(+xs: List<&2, Bool>, +n: Nat, +prev: Nat, h: N.le(prev, n)) ->
  N.le(prev, last(Scan.run(xs, G.Progress{n, prev}))):
  match xs:
    case Nil{}:
      N.le_refl(prev)
    case Con{False{}, tail}:
      floor(tail, 1n+n, prev, N.le_trans(prev, n, 1n+n, h, N.le_succ(n)))
    case Con{True{}, +tail}:
      N.le_trans(prev, 1n+n, last(Scan.run(tail, G.Progress{1n+n, 1n+n})), N.le_trans(prev, n, 1n+n, h, N.le_succ(n)), floor(tail, 1n+n, 1n+n, N.le_refl(1n+n)))

def used_at(xs: List<&2, Bool>, i: Nat) -> Bool:
  match xs i:
    case Nil{} _:
      False{}
    case Con{used, _} 0n:
      used
    case Con{_, tail} 1n+k:
      used_at(tail, k)

def seen(+xs: List<&2, Bool>, +i: Nat) -> Data:
  {used_at(xs, i) == True{} : Bool}

def observed(+xs: List<&2, Bool>, +i: Nat, +n: Nat, +prev: Nat, h: seen(xs, i)) ->
  N.lt(Nat.add(i, n), last(Scan.run(xs, G.Progress{n, prev}))):
  match xs i:
    case Nil{} _:
      Empty.absurd(N.lt(Nat.add(i, n), prev), B.false_ne_true()(h))
    case Con{True{}, +tail} 0n:
      N.lt_of_succ_le(n, last(Scan.run(tail, G.Progress{1n+n, 1n+n})), floor(tail, 1n+n, 1n+n, N.le_refl(1n+n)))
    case Con{False{}, tail} 0n:
      Empty.absurd(N.lt(n, last(Scan.run(tail, G.Progress{1n+n, prev}))), B.false_ne_true()(h))
    case Con{+used, +tail} 1n+ +k:
      %N.add_succ(k, n) : N.lt(_, last(Scan.run(tail, G.observe(used, G.Progress{n, prev}))))
      observed(tail, k, 1n+n, Bool.pick(Nat, used, 1n+n, prev), h)

def finish(xs: List<&2, Bool>) -> G.Progress:
  Scan.run(xs, G.Progress{0n, 0n})

# Each used index is within the gap from the saved floor or the preceding hit.
def connected(indices: List<&2, Nat>, +gap: Nat, start: Nat) -> Type:
  match indices:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      N.lt(i, Nat.add(gap, start)) & connected(rest, gap, 1n+i)

# A correct birthday and complete history expose each used address if inspected.
def history(indices: List<&2, Nat>, +xs: List<&2, Bool>) -> Type:
  match indices:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      (N.lt(i, count(finish(xs))) -> seen(xs, i)) & history(rest, xs)

def covered(indices: List<&2, Nat>, +xs: List<&2, Bool>, +next: Nat) -> Type:
  match indices:
    case Nil{}:
      Unit
    case Con{+i, rest}:
      seen(xs, i) & N.lt(i, next) & covered(rest, xs, next)

def before_end(+xs: List<&2, Bool>, +i: Nat, hit: seen(xs, i)) -> N.lt(i, last(finish(xs))):
  %N.add_zero(i) : N.lt(_, last(finish(xs)))
  observed(xs, i, 0n, 0n, hit)

def bounds(+p: G.Progress, +gap: Nat, +saved: Nat, done: {G.complete(p, gap, saved) == True{} : Bool}) ->
  {Bool.and(Nat.is_le(Nat.add(gap, last(p)), count(p)), Nat.is_le(Nat.add(gap, saved), count(p))) == True{} : Bool}:
  match p:
    case G.Progress{_, _}:
      done

def reach(+indices: List<&2, Nat>, +xs: List<&2, Bool>, +gap: Nat, +start: Nat, +next: Nat,
  bound: N.le(Nat.add(gap, start), count(finish(xs))), +stop: N.le(Nat.add(gap, last(finish(xs))), count(finish(xs))),
  +raised: N.le(last(finish(xs)), next), chain: connected(indices, gap, start), facts: history(indices, xs)) -> covered(indices, xs, next):
  match indices:
    case Nil{}:
      Unit{}
    case Con{+i, +tail}:
      (near, rest) = chain
      (hit, more) = facts
      +inside = N.lt_of_lt_of_le(i, Nat.add(gap, start), count(finish(xs)), near, bound)
      +end = last(finish(xs))
      +found = hit(inside)
      +before = before_end(xs, i, found)
      step = N.le_trans(Nat.add(gap, 1n+i), Nat.add(gap, end), count(finish(xs)), N.add_le_add_left(1n+i, end, gap, N.succ_le_of_lt(i, end, before)), stop)
      (found, (N.lt_of_lt_of_le(i, end, next, before, raised), reach(tail, xs, gap, 1n+i, next, step, stop, raised, rest, more)))

def branch(+indices: List<&2, Nat>, +xs: List<&2, Bool>, +gap: Nat, +saved: Nat, +done: {G.complete(finish(xs), gap, saved) == True{} : Bool}, chain: connected(indices, gap, saved), facts: history(indices, xs)) ->
  N.le(saved, Nat.max(saved, last(finish(xs)))) & covered(indices, xs, Nat.max(saved, last(finish(xs)))):
  +end = last(finish(xs))
  +n = count(finish(xs))
  +a = Nat.is_le(Nat.add(gap, end), n)
  +b = Nat.is_le(Nat.add(gap, saved), n)
  +ok = bounds(finish(xs), gap, saved, done)
  (N.le_max_left(saved, end), reach(indices, xs, gap, saved, Nat.max(saved, end), B.eq_true_of_and_right(a, b, ok), B.eq_true_of_and_left(a, b, ok), N.le_max_right(saved, end), chain, facts))

law discovery:
  for +change: Bool
  for +current: C.Cursors
  for +saved: C.Cursors
  for +indices: List<&2, Nat>
  for +xs: List<&2, Bool>
  for +gap: Nat
  for +done: {G.complete(finish(xs), gap, C.get(change, C.restore(current, saved))) == True{} : Bool}
  for chain: connected(indices, gap, C.get(change, C.restore(current, saved)))
  for facts: history(indices, xs)
  N.le(Nat.max(C.get(change, current), C.get(change, saved)), Nat.max(C.get(change, C.restore(current, saved)), last(finish(xs)))) &
  covered(indices, xs, Nat.max(C.get(change, C.restore(current, saved)), last(finish(xs))))

def discovery(change, current, saved, indices, xs, gap, done, chain, facts):
  match change current saved:
    case True{} C.Cursors{_, b} C.Cursors{_, d}:
      branch(indices, xs, gap, Nat.max(b, d), done, chain, facts)
    case False{} C.Cursors{a, _} C.Cursors{c, _}:
      branch(indices, xs, gap, Nat.max(a, c), done, chain, facts)
