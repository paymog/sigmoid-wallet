import Base

type Saved is Data:
  Saved{sender: String, nonce: String, hash: String, signed: String}

type Observation is Data:
  Known{status: String}
  Missing{pending_nonce: String}

type Decision is Data:
  Report{status: String}
  Post{payment: Saved}

def decide(observation: Observation, submit: Bool, +payment: Saved) -> Decision:
  match observation:
    case Known{status}:
      Report{status}
    case Missing{current}:
      Saved{_, nonce, _, _} = payment
      Bool.pick(Decision, String.eq(current, nonce), Bool.pick(Decision, submit, Post{payment}, Report{"missing"}), Report{"nonce conflict"})
