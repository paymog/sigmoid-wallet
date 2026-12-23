import Base

type Key is Data:
  Nonce{chain: String, sender: String, nonce: String}

type Role is Data:
  Original{}
  SpeedUp{original: String}
  Cancellation{original: String}

type Candidate is Data:
  Candidate{key: Key, id: String, role: Role}

type Slot is Data:
  Free{}
  Reserved{original: String}
  Invalid{plans: String}

type Decision is Data:
  Admit{}
  Refuse{reason: String}

def same(a: Key, b: Key) -> Bool:
  match a b:
    case Nonce{chain, sender, nonce} Nonce{other, address, number}:
      String.eq(chain, other) && (String.eq(sender, address) && String.eq(nonce, number))

def linked(slot: Slot, parent: String) -> Decision:
  match slot:
    case Free{}: Refuse{"No original plan for this nonce"}
    case Invalid{plans}: Refuse{"Conflicting plans for this nonce: " ++ plans}
    case Reserved{root}:
      Bool.pick(Decision, String.eq(root, parent), Admit{}, Refuse{"Wrong original plan for this nonce"})

def reserve(slot: Slot) -> Decision:
  match slot:
    case Free{}: Admit{}
    case Reserved{id}: Refuse{"Nonce already reserved by plan " ++ id}
    case Invalid{plans}: Refuse{"Conflicting plans for this nonce: " ++ plans}

def decide(matches: Bool, slot: Slot, role: Role) -> Decision:
  match matches role:
    case False{} _: Refuse{"Network, sender or nonce does not match"}
    case True{} Original{}: reserve(slot)
    case True{} SpeedUp{parent}: linked(slot, parent)
    case True{} Cancellation{parent}: linked(slot, parent)

def admit(key: Key, slot: Slot, candidate: Candidate) -> Decision:
  match candidate:
    case Candidate{other, _, role}: decide(same(key, other), slot, role)
