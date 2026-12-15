import Base
import ./cursor.bend as C
import bend-mathlib@0.8.0.0/nat.bend as N

def trace(xs: List<&2, Bool>, state: C.Cursors) -> C.Cursors:
  match xs:
    case Nil{}:
      state
    case Con{branch, rest}:
      trace(rest, C.advance(branch, state))

def monotone(branch: Bool, step: Bool, state: C.Cursors) ->
  N.le(C.get(branch, state), C.get(branch, C.advance(step, state))):
  match branch step state:
    case True{} True{} C.Cursors{_, n}:
      N.le_succ(n)
    case True{} False{} C.Cursors{_, n}:
      N.le_refl(n)
    case False{} True{} C.Cursors{n, _}:
      N.le_refl(n)
    case False{} False{} C.Cursors{n, _}:
      N.le_succ(n)

def later(+xs: List<&2, Bool>, +branch: Bool, +state: C.Cursors) ->
  N.le(C.get(branch, state), C.get(branch, trace(xs, state))):
  match xs:
    case Nil{}:
      N.le_refl(C.get(branch, state))
    case Con{+step, +rest}:
      +next = C.advance(step, state)
      N.le_trans(C.get(branch, state), C.get(branch, next), C.get(branch, trace(rest, next)), monotone(branch, step, state), later(rest, branch, next))

law recovery_floor:
  for +branch: Bool
  for +current: C.Cursors
  for +saved: C.Cursors
  for +steps: List<&2, Bool>
  N.le(Nat.max(C.get(branch, current), C.get(branch, saved)), C.get(branch, trace(steps, C.restore(current, saved))))

def recovery_floor(branch, current, saved, steps):
  match branch current saved:
    case True{} C.Cursors{a, b} C.Cursors{c, d}:
      later(steps, True{}, C.Cursors{Nat.max(a, c), Nat.max(b, d)})
    case False{} C.Cursors{a, b} C.Cursors{c, d}:
      later(steps, False{}, C.Cursors{Nat.max(a, c), Nat.max(b, d)})

law reserve_exact:
  for +change: Bool
  for +receive_index: Nat
  for +change_index: Nat
  {C.reserve(change, C.Cursors{receive_index, change_index}) ==
    Bool.pick(Maybe<&2, C.Reservation>, change,
      Bool.pick(Maybe<&2, C.Reservation>, Nat.is_lt(change_index, 2147483648n),
        Some{C.Reservation{change_index, C.Cursors{receive_index, 1n+change_index}}}, None{}),
      Bool.pick(Maybe<&2, C.Reservation>, Nat.is_lt(receive_index, 2147483648n),
        Some{C.Reservation{receive_index, C.Cursors{1n+receive_index, change_index}}}, None{})) : Maybe<&2, C.Reservation>}

def reserve_exact(change, receive_index, change_index):
  match change:
    case True{}:
      {==}
    case False{}:
      {==}

law fresh:
  for +branch: Bool
  for +state: C.Cursors
  for +rest: List<&2, Bool>
  for +i: Nat
  for +next: C.Cursors
  for accepted: {C.reserve(branch, state) == Some{C.Reservation{i, next}} : Maybe<&2, C.Reservation>}
  N.lt(i, C.get(branch, trace(rest, next))) & {C.get(Bool.not(branch), state) == C.get(Bool.not(branch), next) : Nat}

def claim(+branch: Bool, +state: C.Cursors, +rest: List<&2, Bool>, result: Maybe<&2, C.Reservation>) -> Type:
  match result:
    case None{}:
      Unit
    case Some{C.Reservation{+i, +next}}:
      N.lt(i, C.get(branch, trace(rest, next))) & {C.get(Bool.not(branch), state) == C.get(Bool.not(branch), next) : Nat}

def step(ok: Bool, +branch: Bool, +state: C.Cursors, +rest: List<&2, Bool>) ->
  claim(branch, state, rest, Bool.pick(Maybe<&2, C.Reservation>, ok, Some{C.Reservation{C.get(branch, state), C.advance(branch, state)}}, None{})):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      match branch state:
        case True{} C.Cursors{+a, +b}:
          (N.lt_of_succ_le(b, C.get(True{}, trace(rest, C.Cursors{a, 1n+b})), later(rest, True{}, C.Cursors{a, 1n+b})), {==})
        case False{} C.Cursors{+a, +b}:
          (N.lt_of_succ_le(a, C.get(False{}, trace(rest, C.Cursors{1n+a, b})), later(rest, False{}, C.Cursors{1n+a, b})), {==})

def fresh(branch, state, rest, i, next, accepted):
  %accepted : claim(branch, state, rest, _)
  step(Nat.is_lt(C.get(branch, state), 2147483648n), branch, state, rest)
