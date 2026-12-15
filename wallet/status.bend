import Base

type State is Data:
  Mined{depth: Nat}
  Pending{}
  Detached{in_pool: Bool}
  Replaced{by: String}
  Conflicted{by: String}
  Missing{}

def classify(depth: Nat, rival: String, confirmed: Bool, prior: Bool, pool: Bool) -> State:
  match depth rival confirmed prior pool:
    case 1n+k _ _ _ _:
      Mined{1n+k}
    case 0n SCon{c, t} True{} _ _:
      Conflicted{SCon{c, t}}
    case 0n SCon{c, t} False{} _ _:
      Replaced{SCon{c, t}}
    case 0n SNil{} _ True{} found:
      Detached{found}
    case 0n SNil{} _ False{} True{}:
      Pending{}
    case 0n SNil{} _ False{} False{}:
      Missing{}

def show(state: State) -> String:
  match state:
    case Mined{n}:
      "mined " ++ Nat.show(n)
    case Pending{}:
      "pending"
    case Detached{pool}:
      Bool.pick(String, pool, "detached pending", "detached")
    case Replaced{id}:
      "replaced by " ++ id
    case Conflicted{id}:
      "conflicted with " ++ id
    case Missing{}:
      "not in mempool"
