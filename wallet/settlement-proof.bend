import Base
import ./settlement.bend as S
import ./status.bend as B
import ./evm-retry.bend as E
import ./sol-retry.bend as Sol
import ../hype/attempt.bend as H
import bend-mathlib@0.8.0.0/string.bend as Str

def unsent(x: S.Outcome) -> Bool:
  match x:
    case S.Unsent{}: True{}
    case _: False{}

def final(x: S.Outcome) -> Bool:
  match x:
    case S.Finalized{}: True{}
    case _: False{}

def evidence(x: S.Evidence) -> Bool:
  match x:
    case S.Solana{S.Final{}}: True{}
    case S.HyperCore{S.Ledger{}}: True{}
    case _: False{}

law settlement:
  for +attempt: Bool
  for +saved: S.Evidence
  {unsent(S.classify(attempt, saved)) == Bool.not(attempt) : Bool} &
  {final(S.classify(attempt, saved)) == (attempt && evidence(saved)) : Bool}

def settlement(attempt, saved):
  match attempt saved:
    case False{} _: ({==}, {==})
    case True{} S.Bitcoin{B.Mined{_}, _}: ({==}, {==})
    case True{} S.Bitcoin{B.Pending{}, _}: ({==}, {==})
    case True{} S.Bitcoin{B.Detached{True{}}, _}: ({==}, {==})
    case True{} S.Bitcoin{B.Detached{False{}}, _}: ({==}, {==})
    case True{} S.Bitcoin{B.Replaced{_}, _}: ({==}, {==})
    case True{} S.Bitcoin{B.Conflicted{_}, _}: ({==}, {==})
    case True{} S.Bitcoin{B.Missing{}, _}: ({==}, {==})
    case True{} S.Ethereum{S.Sending{}}: ({==}, {==})
    case True{} S.Ethereum{S.Waiting{}}: ({==}, {==})
    case True{} S.Ethereum{S.Absent{}}: ({==}, {==})
    case True{} S.Ethereum{S.Receipt{True{}}}: ({==}, {==})
    case True{} S.Ethereum{S.Receipt{False{}}}: ({==}, {==})
    case True{} S.Ethereum{S.Conflict{True{}}}: ({==}, {==})
    case True{} S.Ethereum{S.Conflict{False{}}}: ({==}, {==})
    case True{} S.Solana{S.Checking{}}: ({==}, {==})
    case True{} S.Solana{S.Seen{}}: ({==}, {==})
    case True{} S.Solana{S.InBlock{}}: ({==}, {==})
    case True{} S.Solana{S.Final{}}: ({==}, {==})
    case True{} S.Solana{S.Error{}}: ({==}, {==})
    case True{} S.Solana{S.LiveMissing{}}: ({==}, {==})
    case True{} S.Solana{S.TooLate{}}: ({==}, {==})
    case True{} S.HyperCore{S.Ambiguous{}}: ({==}, {==})
    case True{} S.HyperCore{S.Accepted{}}: ({==}, {==})
    case True{} S.HyperCore{S.Rejected{}}: ({==}, {==})
    case True{} S.HyperCore{S.Ledger{}}: ({==}, {==})

law bitcoin_retry:
  for +state: B.State
  for +accepted: Bool
  {S.retry(S.bitcoin(state, accepted)) == (unseen(state) && Bool.not(accepted)) : Bool}

def unseen(s: B.State) -> Bool:
  match s:
    case B.Missing{}: True{}
    case B.Detached{False{}}: True{}
    case _: False{}

def bitcoin_retry(state, accepted):
  match state:
    case B.Mined{_}: {==}
    case B.Pending{}: {==}
    case B.Detached{False{}}: {==}
    case B.Detached{True{}}: {==}
    case B.Conflicted{_}: {==}
    case B.Replaced{_}: {==}
    case B.Missing{}: {==}

law evm_retry:
  for +state: S.Evm
  for +sender: String
  for +nonce: String
  for +hash: String
  for +raw: String
  {Bool.pick(E.Decision, S.retry(S.evm(state)), E.Post{E.Saved{sender, nonce, hash, raw}}, E.Report{"wait"}) ==
   E.decide(observe(state, nonce), True{}, E.Saved{sender, nonce, hash, raw}) : E.Decision}

def observe(state: S.Evm, nonce: String) -> E.Observation:
  match state:
    case S.Absent{}: E.Missing{nonce}
    case _: E.Known{"wait"}

def evm_retry(state, sender, nonce, hash, raw):
  match state:
    case S.Absent{}:
      +saved : E.Saved = E.Saved{sender, nonce, hash, raw}
      %Str.eq_refl_sym(nonce) : {E.Post{saved} == Bool.pick(E.Decision, _, E.Post{saved}, E.Report{"nonce conflict"}) : E.Decision}
      {==}
    case S.Sending{}: {==}
    case S.Waiting{}: {==}
    case S.Receipt{True{}}: {==}
    case S.Receipt{False{}}: {==}
    case S.Conflict{True{}}: {==}
    case S.Conflict{False{}}: {==}

law sol_retry:
  for +state: S.Sol
  for +status: String
  {S.retry(S.sol(state)) == check(Sol.decide(missing(state), True{}, live(state), status)) : Bool}

def missing(s: S.Sol) -> Bool:
  match s:
    case S.LiveMissing{}: True{}
    case S.TooLate{}: True{}
    case _: False{}

def live(s: S.Sol) -> Bool:
  match s:
    case S.TooLate{}: False{}
    case _: True{}

def check(d: Sol.Decision) -> Bool:
  match d:
    case Sol.CheckHash{}: True{}
    case _: False{}

def sol_retry(state, status):
  match state:
    case S.Checking{}: {==}
    case S.Seen{}: {==}
    case S.InBlock{}: {==}
    case S.Final{}: {==}
    case S.Error{}: {==}
    case S.LiveMissing{}: {==}
    case S.TooLate{}: {==}

def post(d: H.Decision) -> Bool:
  H.Decision{p, _} = d
  p

law core_retry:
  for +state: S.Core
  for +explicit: Bool
  {S.retry(S.core(state)) == post(H.decide(explicit, H.Attempted{})) : Bool}

def core_retry(state, explicit):
  match state explicit:
    case S.Ambiguous{} True{}: {==}
    case S.Ambiguous{} False{}: {==}
    case S.Accepted{} True{}: {==}
    case S.Accepted{} False{}: {==}
    case S.Rejected{} True{}: {==}
    case S.Rejected{} False{}: {==}
    case S.Ledger{} True{}: {==}
    case S.Ledger{} False{}: {==}
