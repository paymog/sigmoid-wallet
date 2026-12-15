import Base
import ./gap.bend as Gap
import bend-mathlib@0.8.0.0/nat.bend as N

def run(xs: List<&2, Bool>, state: Gap.Progress) -> Gap.Progress:
  match xs:
    case Nil{}:
      state
    case Con{used, tail}:
      run(tail, Gap.observe(used, state))

def empty_suffix(xs: List<&2, Bool>, count: Nat) -> Nat:
  match xs:
    case Nil{}:
      count
    case Con{True{}, rest}:
      empty_suffix(rest, 0n)
    case Con{False{}, rest}:
      empty_suffix(rest, 1n+count)

def end_index(xs: List<&2, Bool>, count: Nat) -> Nat:
  match xs:
    case Nil{}:
      count
    case Con{_, rest}:
      end_index(rest, 1n+count)

law complete_exact:
  for +activity: List<&2, Bool>
  for +gap: Nat
  for +reserved: Nat
  {Gap.complete(run(activity, Gap.Progress{0n, 0n}), gap, reserved) ==
    Bool.and(Nat.is_le(gap, empty_suffix(activity, 0n)), Nat.is_le(Nat.add(gap, reserved), end_index(activity, 0n))) : Bool}

def suffix(+xs: List<&2, Bool>, +last: Nat, +empty: Nat, +gap: Nat, +reserved: Nat) ->
  {Gap.complete(run(xs, Gap.Progress{Nat.add(empty, last), last}), gap, reserved) ==
    Bool.and(Nat.is_le(gap, empty_suffix(xs, empty)), Nat.is_le(Nat.add(gap, reserved), end_index(xs, Nat.add(empty, last)))) : Bool}:
  match xs:
    case Nil{}:
      Equal.cong(Bool, Bool, b => Bool.and(b, Nat.is_le(Nat.add(gap, reserved), Nat.add(empty, last))), Nat.is_le(Nat.add(gap, last), Nat.add(empty, last)), Nat.is_le(gap, empty), Equal.sym(Bool, Nat.is_le(gap, empty), Nat.is_le(Nat.add(gap, last), Nat.add(empty, last)), N.add_le_add_iff_right(gap, empty, last)))
    case Con{True{}, tail}:
      suffix(tail, 1n+Nat.add(empty, last), 0n, gap, reserved)
    case Con{False{}, tail}:
      suffix(tail, last, 1n+empty, gap, reserved)

def complete_exact(activity, gap, reserved):
  suffix(activity, 0n, 0n, gap, reserved)
