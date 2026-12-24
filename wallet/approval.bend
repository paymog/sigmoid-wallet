import Base
import ./result.bend as R
import ./plan.bend as Plan

type Mode is Data:
  Human{}
  Validate{identity: String, saved: String}
  Progress{}
  Submit{identity: String}

def command(mode: Mode) -> String:
  match mode:
    case Human{}: ""
    case Validate{_, _}: "validate-return"
    case Progress{}: "cosigners"
    case Submit{_}: "submit-plan"

def fail(-A: Type, mode: Mode, message: String) -> IO(A):
  match mode:
    case Human{}: IO.die(A, 1, message)
    case other: R.fail(A, command(other), "invalid_return", message)

def check(mode: Mode, ok: Bool, message: String) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: fail(Unit, mode, message)

def require(-A: Data, mode: Mode, value: Maybe<&2, A>, message: String) -> IO(A):
  match value:
    case Some{x}: IO.pure(A, x)
    case None{}: fail(A, mode, message)

def accepted(-A: Data, mode: Mode, result: Result<&2, &2, String, A>) -> IO(A):
  match result:
    case Done{x}: IO.pure(A, x)
    case Fail{msg}: fail(A, mode, msg)

def pass(-A: Type, mode: Mode, result: Result<&1, &1, U32 & String, A>) -> IO(A):
  match mode result:
    case _ Done{x}: IO.pure(A, x)
    case Human{} Fail{(code, msg)}: IO.die(A, code, msg)
    case other Fail{(_, msg)}: fail(A, other, msg)

def checked(-A: Type, mode: Mode, action: IO(Result<&1, &1, U32 & String, A>)) -> IO(A):
  IO.bind(Result<&1, &1, U32 & String, A>, A, action, pass(A, mode))

def success(cmd: String, identity: String, state: String, txid: String) -> IO(Unit):
  object = "{\"identity\":" ++ R.quote(identity) ++ ",\"signed\":true,\"txid\":" ++ R.quote(txid) ++ Plan.facts(state) ++ "}"
  IO.print(R.encode(R.Success{cmd, object}))

def done(mode: Mode, txid: String, state: String, human: String) -> IO(Unit):
  match mode:
    case Human{}: IO.print(human)
    case Validate{identity, saved}: success("validate-return", identity, saved, txid)
    case Progress{}: fail(Unit, Progress{}, "Expected a cosigner report")
    case Submit{identity}: success("submit-plan", identity, state, txid)
