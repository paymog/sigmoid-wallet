import Base

type State is Data:
  Unposted{}
  Attempted{}

type Decision is Data:
  Decision{post: Bool, next: State}

def decide(explicit: Bool, state: State) -> Decision:
  match explicit state:
    case True{} Unposted{}:
      Decision{True{}, Attempted{}}
    case False{} Unposted{}:
      Decision{False{}, Unposted{}}
    case _ Attempted{}:
      Decision{False{}, Attempted{}}
