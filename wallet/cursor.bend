import Base

type Cursors is Data:
  Cursors{receive: Nat, change: Nat}

def get(change: Bool, state: Cursors) -> Nat:
  Cursors{external, internal} = state
  Bool.pick(Nat, change, internal, external)

def restore(current: Cursors, saved: Cursors) -> Cursors:
  Cursors{a, b} = current
  Cursors{c, d} = saved
  Cursors{Nat.max(a, c), Nat.max(b, d)}

def advance(change: Bool, state: Cursors) -> Cursors:
  Cursors{+external, +internal} = state
  Bool.pick(Cursors, change, Cursors{external, 1n+internal}, Cursors{1n+external, internal})

type Reservation is Data:
  Reservation{index: Nat, next: Cursors}

def reserve(+change: Bool, +state: Cursors) -> Maybe<&2, Reservation>:
  +index = get(change, state)
  Bool.pick(Maybe<&2, Reservation>, Nat.is_lt(index, 2147483648n), Some{Reservation{index, advance(change, state)}}, None{})
