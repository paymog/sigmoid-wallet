import Base
import ./token.bend as Token
import ../approval.bend as Approval
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ./wire.bend as Wire
import ./intent.bend as Intent
import ./policy.bend as Spend
import ../spend/decision.bend as G
import ../spend/facts.bend as F

def Octets() -> Data:
  Wire.Octets

def display(lines: List<&2, String>) -> IO(Unit):
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{line, tail}:
      do IO<Unit>:
        IO.print_err(line)
        display(tail)

def sign_approved(key: Maybe<&2, Octets>, preimage: Octets, signed: Octets -> Octets) -> IO(Unit):
  do IO<Unit>:
    digest : Octets <- Keys.keccak(preimage)
    secret : Octets <- Keys.unlock(Octets, key)
    rs : Octets <- Keys.recoverable(secret, digest)
    sig : Octets <- Input.require(Octets, Wire.signature(rs), "Invalid recoverable signature")
    IO.print("0x" ++ Keys.hex(signed(sig)))

def approve(-P: Data, mode: Policy.Mode, signer: String, key: Maybe<&2, Octets>, text: String, own: String,
  accepted: Spend.Accepted<P>, signed: P -> Octets -> Octets) -> IO(Unit):
  Spend.Accepted{plan, scope, lines, preimage, +facts} = accepted
  F.Facts{_, _, _, _, _, fee} = facts
  do IO<Unit>:
    display(lines)
    IO.print_err("Total fee bound: " ++ F.decimal(fee) ++ " wei")
    Approval.authorize(mode, scope, signer, text, Some{G.Evidence{facts, own, []}}, _ => sign_approved(key, preimage, signed(plan)))

def token(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(text), 390n), "Oversize ERC-20 request")
    raw : Octets <- Keys.unhex(String.drop(text, 8n))
    accepted : Spend.Accepted<Token.Payment> <- Input.accepted(Spend.Accepted<Token.Payment>, Spend.decide_token(raw, network, signer))
    approve(Token.Payment, mode, signer, key, text, own, accepted, Token.signed)

def sign(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(String.take(text, 2n), "0x"), "Expected 0x-prefixed transaction hex")
    Input.check(Nat.is_le(String.length(text), 354n), "EIP-1559 transaction exceeds native transfer size limit")
    raw : Octets <- Keys.unhex(String.drop(text, 2n))
    accepted : Spend.Accepted<Intent.Plan> <- Input.accepted(Spend.Accepted<Intent.Plan>, Spend.decide(raw, network, signer))
    approve(Intent.Plan, mode, signer, key, text, own, accepted, Intent.signed)
