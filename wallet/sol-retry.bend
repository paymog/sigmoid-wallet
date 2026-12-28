import Base
import ../decoding.bend as D
import bend-kit-int@0.2.0.0/int.bend as Int

type Decision is Data:
  Report{status: String}
  CheckHash{}

def decide(missing: Bool, submit: Bool, live: Bool, state: String) -> Decision:
  match missing submit live:
    case False{} _ _:
      Report{state}
    case True{} _ False{}:
      Report{"expired"}
    case True{} False{} True{}:
      Report{"missing"}
    case True{} True{} True{}:
      CheckHash{}

def current(now: Int.U64, expiry: Int.U64) -> Bool:
  Int.U64.is_le(now, expiry)

def release(valid: Bool, raw: D.Octets) -> Maybe<&2, D.Octets>:
  Bool.pick(Maybe<&2, D.Octets>, valid, Some{raw}, None{})

type Action is Data:
  Send{raw: D.Octets}
  Keep{state: String}
  Stop{state: String}

type Access is Data:
  Behind{}
  Spent{}
  Blocked{}
  Live{}

def access(fresh: Bool, held: Bool, same: Bool, unchanged: Bool, authorized: Bool) -> Access:
  match fresh held same unchanged authorized:
    case False{} _ _ _ _: Behind{}
    case True{} False{} _ _ _: Spent{}
    case True{} True{} False{} _ _: Blocked{}
    case True{} True{} True{} False{} _: Spent{}
    case True{} True{} True{} True{} False{}: Blocked{}
    case True{} True{} True{} True{} True{}: Live{}

def step(access: Access, status: Maybe<&2, String>, final: Bool, submit: Bool, raw: D.Octets) -> Action:
  match access status final submit:
    case Behind{} None{} _ _: Keep{"nonce-stale"}
    case Behind{} Some{s} True{} _: Stop{s}
    case Behind{} Some{s} False{} _: Keep{s}
    case Spent{} None{} _ _: Stop{"nonce-unavailable"}
    case Spent{} Some{s} _ _: Stop{s}
    case Blocked{} None{} _ _: Keep{"nonce-blocked"}
    case Blocked{} Some{s} True{} _: Stop{s}
    case Blocked{} Some{s} False{} _: Keep{s}
    case Live{} Some{s} True{} _: Stop{s}
    case Live{} Some{s} False{} _: Keep{s}
    case Live{} None{} _ False{}: Keep{"missing"}
    case Live{} None{} _ True{}: Send{raw}

def durable(account: String, payer: String, value: String, observed: String, authority: String, nonce: String,
    saved: Int.U64, slot: Int.U64, held: Bool, submit: Bool, status: Maybe<&2, String>, final: Bool, raw: D.Octets) -> Action:
  state = access(Int.U64.is_le(saved,slot), held, String.eq(account, observed), String.eq(value, nonce), String.eq(payer, authority))
  step(state, status, final, submit, raw)
