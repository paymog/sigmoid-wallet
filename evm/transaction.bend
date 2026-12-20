import Base
import ./token.bend as Token
import ../approval.bend as Approval
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ./wire.bend as Wire
import ./intent.bend as Intent
import ./review.bend as Review
import ./address.bend as Address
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

def sign_approved(key: Maybe<&2, Octets>, +plan: Intent.Plan) -> IO(Unit):
  do IO<Unit>:
    digest : Octets <- Keys.keccak(Intent.preimage(plan))
    secret : Octets <- Keys.unlock(Octets, key)
    rs : Octets <- Keys.recoverable(secret, digest)
    sig : Octets <- Input.require(Octets, Wire.signature(rs), "Invalid recoverable signature")
    IO.print("0x" ++ Keys.hex(Intent.signed(plan, sig)))

def sign_token(key: Maybe<&2, Octets>, +p: Token.Payment) -> IO(Unit):
  do IO<Unit>:
    digest : Octets <- Keys.keccak(Token.raw(p))
    secret : Octets <- Keys.unlock(Octets, key)
    rs : Octets <- Keys.recoverable(secret, digest)
    sig : Octets <- Input.require(Octets, Wire.signature(rs), "Invalid recoverable signature")
    IO.print("0x" ++ Keys.hex(Token.signed(p, sig)))

def evidence(facts: Maybe<&2, F.Facts>, own: String) -> Maybe<&2, G.Evidence>:
  match facts:
    case None{}:
      None{}
    case Some{f}:
      Some{G.Evidence{f, own, []}}

def token(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, +network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(text), 390n), "Oversize ERC-20 request")
    raw : Octets <- Keys.unhex(String.drop(text, 8n))
    +p : Token.Payment <- Input.accepted(Token.Payment, Token.prepare(raw, network))
    display(Token.lines(~Keys.hex, p))
    Approval.authorize(mode, Token.scope(network), signer, text, evidence(Spend.token(signer, p), own), _ => sign_token(key, p))

def sign(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(String.take(text, 2n), "0x"), "Expected 0x-prefixed transaction hex")
    Input.check(Nat.is_le(String.length(text), 354n), "EIP-1559 transaction exceeds native transfer size limit")
    raw : Octets <- Keys.unhex(String.drop(text, 2n))
    +plan : Intent.Plan <- Input.accepted(Intent.Plan, Intent.prepare(raw, network))
    lines : List<&2, String> <- Input.require(List<&2, String>, Address.review(Keys.hex, plan), "EVM recipient address did not round trip")
    display(lines)
    Approval.authorize(mode, Review.scope(plan), signer, text, evidence(Spend.native(signer, plan), own), _ => sign_approved(key, plan))
