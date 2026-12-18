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
