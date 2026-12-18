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

type Transfer is Data:
  Transfer{network: String, token: String, sender: String, nonce: String, recipient: String, units: String}

def matches(plan: Transfer, observation: Transfer) -> Bool:
  Transfer{network, token, sender, nonce, recipient, units} = plan
  Transfer{chain, asset, user, time, dest, amount} = observation
  String.eq(network, chain) && String.eq(token, asset) && String.eq(sender, user) &&
    String.eq(nonce, time) && String.eq(recipient, dest) && String.eq(units, amount)

def settled(confirmed: Bool, plan: Transfer, observation: Maybe<&2, Transfer>) -> Bool:
  match confirmed observation:
    case True{} _:
      True{}
    case False{} None{}:
      False{}
    case False{} Some{row}:
      matches(plan, row)
