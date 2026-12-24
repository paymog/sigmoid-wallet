import Base
import ./status.bend as B

type Evm is Data:
  Sending{}
  Waiting{}
  Absent{}
  Receipt{success: Bool}
  Conflict{winner: Bool}

type Sol is Data:
  Checking{}
  Seen{}
  InBlock{}
  Final{}
  Error{}
  LiveMissing{}
  TooLate{}

type Core is Data:
  Ambiguous{}
  Accepted{}
  Rejected{}
  Ledger{}

type Evidence is Data:
  Bitcoin{seen: B.State, acknowledged: Bool}
  Ethereum{state: Evm}
  Solana{state: Sol}
  HyperCore{state: Core}

type Outcome is Data:
  Unsent{}
  Uncertain{retry: Bool}
  Submitted{}
  Confirmed{}
  Finalized{}
  Failed{}
  Replaced{}
  Expired{}

def bitcoin(state: B.State, accepted: Bool) -> Outcome:
  match state:
    case B.Mined{_}: Confirmed{}
    case B.Pending{}: Submitted{}
    case B.Detached{True{}}: Submitted{}
    case B.Detached{False{}}: Uncertain{Bool.not(accepted)}
    case B.Missing{}: Uncertain{Bool.not(accepted)}
    case _: Replaced{}

def evm(state: Evm) -> Outcome:
  match state:
    case Waiting{}: Submitted{}
    case Receipt{True{}}: Confirmed{}
    case Receipt{False{}}: Failed{}
    case Conflict{True{}}: Replaced{}
    case Absent{}: Uncertain{True{}}
    case _: Uncertain{False{}}

def sol(state: Sol) -> Outcome:
  match state:
    case Checking{}: Uncertain{False{}}
    case Seen{}: Submitted{}
    case InBlock{}: Confirmed{}
    case Final{}: Finalized{}
    case Error{}: Failed{}
    case LiveMissing{}: Uncertain{True{}}
    case TooLate{}: Expired{}

def core(state: Core) -> Outcome:
  match state:
    case Ambiguous{}: Uncertain{False{}}
    case Accepted{}: Submitted{}
    case Rejected{}: Failed{}
    case Ledger{}: Finalized{}

def classify(attempt: Bool, saved: Evidence) -> Outcome:
  match attempt saved:
    case False{} _: Unsent{}
    case True{} Bitcoin{state, accepted}: bitcoin(state, accepted)
    case True{} Ethereum{state}: evm(state)
    case True{} Solana{state}: sol(state)
    case True{} HyperCore{state}: core(state)

def retry(value: Outcome) -> Bool:
  match value:
    case Uncertain{allowed}: allowed
    case _: False{}

def name(value: Outcome) -> String:
  match value:
    case Unsent{}: "unsent"
    case Uncertain{_}: "uncertain"
    case Submitted{}: "submitted"
    case Confirmed{}: "confirmed"
    case Finalized{}: "finalized"
    case Failed{}: "failed"
    case Replaced{}: "replaced"
    case Expired{}: "expired"

type ResultRow is Data:
  Row{outcome: Outcome, detail: String, txid: String, actions: String}

def Decision() -> Data:
  Result<&2, &2, String, ResultRow>

type Related is Data:
  Related{name: String, kind: String, outcome: Outcome}

type Group is Data:
  Group{main: Decision, related: List<&2, Related>}

def add(item: Decision, own: Bool, name: String, kind: String, acc: Group) -> Group:
  match item own:
    case Fail{_} False{}: acc
    case Done{Row{value, _, _, _}} False{}:
      Group{main, related} = acc
      Group{main, Related{name, kind, value} <> related}
    case result True{}:
      Group{_, related} = acc
      Group{result, related}
