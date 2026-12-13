import Base
import ../approval.bend as Approval
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ./wire.bend as Wire
import ./intent.bend as Intent
import ./review.bend as Review
import ./address.bend as Address

def Octets() -> Data:
  Wire.Octets

def require_plan(result: Intent.Parse(Intent.Plan)) -> IO(Intent.Plan):
  match result:
    case Done{plan}:
      IO.pure(Intent.Plan, plan)
    case Fail{error}:
      IO.die(Intent.Plan, 1, error)

def display(lines: List<&2, String>) -> IO(Unit):
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{line, tail}:
      do IO<Unit>:
        IO.print_err(line)
        display(tail)

def sign_approved(key: Octets, +plan: Intent.Plan) -> IO(Unit):
  do IO<Unit>:
    digest : Octets <- Keys.keccak(Intent.preimage(plan))
    rs : Octets <- Keys.recoverable(key, digest)
    sig : Octets <- Input.require(Octets, Wire.signature(rs), "Invalid recoverable signature")
    IO.print("0x" ++ Keys.hex(Intent.signed(plan, sig)))

def sign(mode: Policy.Mode, signer: String, key: Octets, network: Intent.Network, +text: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(String.take(text, 2n), "0x"), "Expected 0x-prefixed transaction hex")
    Input.check(Nat.is_le(String.length(text), 354n), "EIP-1559 transaction exceeds native transfer size limit")
    raw : Octets <- Keys.unhex(String.drop(text, 2n))
    +plan : Intent.Plan <- require_plan(Intent.prepare(raw, network))
    lines : List<&2, String> <- Input.require(List<&2, String>, Address.review(Keys.hex, plan), "EVM recipient address did not round trip")
    display(lines)
    Approval.authorize(mode, Review.scope(plan), signer, text, _ => sign_approved(key, plan))
