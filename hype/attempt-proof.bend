import Base
import ./attempt.bend as A

def step(decision: A.Decision, next: A.State -> Nat) -> Nat:
  A.Decision{post, state} = decision
  Nat.add(Bool.pick(Nat, post, 1n, 0n), next(state))

def posts(xs: List<&2, Bool>, state: A.State) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{submit, tail}:
      step(A.decide(submit, state), s => posts(tail, s))

def requested(xs: List<&2, Bool>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{True{}, _}:
      1n
    case Con{False{}, tail}:
      requested(tail)

law once_if_requested:
  for +commands: List<&2, Bool>
  {posts(commands, A.Unposted{}) == requested(commands) : Nat}

def spent(+xs: List<&2, Bool>) -> {posts(xs, A.Attempted{}) == 0n : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{True{}, tail}:
      spent(tail)
    case Con{False{}, tail}:
      spent(tail)

def once_if_requested(commands):
  match commands:
    case Nil{}:
      {==}
    case Con{True{}, tail}:
      %spent(tail) : {1n+posts(tail, A.Attempted{}) == 1n+_ : Nat}
      {==}
    case Con{False{}, tail}:
      once_if_requested(tail)
