import Base

type State<-Q: Data> is Data:
  State{replies: List<&2, List<&2, Nat>>, asked: List<&2, Q>}

type Outcome<-Q: Data, -A: Type> is Type:
  Success{value: A, next: State<Q>}
  Failure{why: String, next: State<Q>}

def Replay(-Q: Data, -A: Type) -> Type:
  State<Q> -> Outcome<Q, A>

def pure(-Q: Data, -A: Type, x: A) -> Replay(Q, A):
  s => Success{x, s}

def fail(-Q: Data, -A: Type, why: String) -> Replay(Q, A):
  s => Failure{why, s}

def resume(-Q: Data, -A: Type, -B: Type, r: Outcome<Q, A>, f: A -> Replay(Q, B)) -> Outcome<Q, B>:
  match r:
    case Success{x, next}:
      f(x, next)
    case Failure{why, next}:
      Failure{why, next}

def bind(-Q: Data, -A: Type, -B: Type, m: Replay(Q, A), f: A -> Replay(Q, B)) -> Replay(Q, B):
  s => resume(Q, A, B, m(s), f)

def ask(-Q: Data, q: Q, s: State<Q>) -> Outcome<Q, List<&2, Nat>>:
  match s:
    case State{Nil{}, qs}:
      Failure{"Missing crypto reply", State{Nil{}, Con{q, qs}}}
    case State{Con{x, xs}, qs}:
      Success{x, State{xs, Con{q, qs}}}
