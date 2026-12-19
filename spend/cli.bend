import Base
import ./state.bend as State
import ./trusted.bend as Trusted
import ./usage.bend as Usage
import ./explain.bend as Explain
import ./attest.bend as Attest
import ./rules.bend as R
import ../approval.bend as Approval
import ../input.bend as Input

def enroll(path: String, replace: Bool) -> IO(Unit):
  do IO<Unit>:
    +rules : R.Rules <- State.file(path)
    State.enroll(rules, replace)
    Approval.rules_digest(rules, IO.print)

def show(id: String) -> IO(Unit):
  do IO<Unit>:
    found : Maybe<&2, R.Rules> <- State.load(id)
    +rules : R.Rules <- Input.require(R.Rules, found, "No spending policy enrolled")
    Approval.rules_digest(rules, digest => IO.print(R.show(rules) ++ digest))

def usage() -> IO(Unit):
  IO.die(Unit, 2, "Usage: sigmoid policy enroll FILE [--replace] | sigmoid policy show SIGNER | sigmoid policy usage SIGNER | sigmoid policy explain SIGNER [CODE] | sigmoid policy quote FILE | sigmoid policy approver | sigmoid policy attest CODE EXPIRY")

def command(kind: String, args: List<String>) -> IO(Unit):
  match kind:
    case "enroll":
      match args:
        case [path]:
          enroll(path, False{})
        case [path, flag]:
          do IO<Unit>:
            Input.check(String.eq(flag, "--replace"), "Expected --replace")
            enroll(path, True{})
        case _:
          usage()
    case "approver":
      match args:
        case Nil{}:
          Attest.approver()
        case _:
          usage()
    case "attest":
      match args:
        case [code, expiry]:
          Attest.attest(code, expiry)
        case _:
          usage()
    case "explain":
      match args:
        case [id]:
          Explain.run(id, "")
        case [id, +code]:
          do IO<Unit>:
            Input.check(R.hex(code, 64n), "Invalid review code")
            Explain.run(id, code)
        case _:
          usage()
    case "quote":
      match args:
        case [path]:
          Trusted.install(path)
        case _:
          usage()
    case "usage":
      match args:
        case [id]:
          Usage.show(id)
        case _:
          usage()
    case "show":
      match args:
        case [id]:
          show(id)
        case _:
          usage()
    case _:
      usage()

def run(args: List<String>) -> IO(Unit):
  match args:
    case kind <> rest:
      command(kind, rest)
    case Nil{}:
      usage()
