import Base

type Receipt is Data:
  Receipt{plan: String, hash: String, success: Bool, height: String, block: String, document: String}

type Seen is Data:
  Absent{}
  Pending{hash: String}
  Mined{receipt: Receipt}
  Invalid{}

type Outcome is Data:
  Unknown{}
  Open{missing: Bool}
  Consumed{}
  Own{receipt: Receipt}
  Other{receipt: Receipt}

def target(seen: Seen, used: Bool) -> Outcome:
  match seen used:
    case Invalid{} _: Unknown{}
    case Mined{receipt} True{}: Own{receipt}
    case Mined{_} False{}: Unknown{}
    case _ True{}: Consumed{}
    case Pending{_} False{}: Open{False{}}
    case Absent{} False{}: Open{True{}}

def rival(receipt: Receipt, rest: Outcome) -> Outcome:
  match rest:
    case Consumed{}: Other{receipt}
    case _: Unknown{}

def decide(seen: Seen, siblings: List<&2, Seen>, used: Bool) -> Outcome:
  match siblings:
    case Nil{}: target(seen, used)
    case Con{Invalid{}, _}: Unknown{}
    case Con{Mined{receipt}, rest}: rival(receipt, decide(seen, rest, used))
    case Con{_, rest}: decide(seen, rest, used)

def eligible(result: Outcome) -> Bool:
  match result:
    case Open{missing}: missing
    case _: False{}
