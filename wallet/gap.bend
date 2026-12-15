import Base

type Progress is Data:
  Progress{scanned: Nat, used_until: Nat}

def observe(used: Bool, state: Progress) -> Progress:
  Progress{+n, prev} = state
  Progress{1n+n, Bool.pick(Nat, used, 1n+n, prev)}

def complete(state: Progress, +gap: Nat, reserved: Nat) -> Bool:
  Progress{+n, last} = state
  Nat.is_le(Nat.add(gap, last), n) && Nat.is_le(Nat.add(gap, reserved), n)
