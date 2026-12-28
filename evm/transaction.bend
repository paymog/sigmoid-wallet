import Base
import ./vault.bend as V
import ./swap.bend as Swap
import ./token.bend as Token
import ./grant.bend as Grant
import ../approval.bend as Approval
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ./wire.bend as Wire
import ./intent.bend as Intent
import ./policy.bend as Spend
import ./deposit.bend as Deposit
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
  network: Intent.Network, accepted: Spend.Accepted<P>, signed: P -> Octets -> Octets) -> IO(Unit):
  Spend.Accepted{plan, scope, lines, preimage, +facts} = accepted
  F.Facts{_, _, _, _, _, fee} = facts
  do IO<Unit>:
    display(lines)
    IO.print_err(Bool.pick(String, Intent.rollup(network), "Execution fee bound: " ++ F.decimal(fee) ++ " wei\nThe signature cannot limit the extra L1 data fee or operator fee. Both can rise before inclusion.", "Total fee bound: " ++ F.decimal(fee) ++ " wei"))
    Approval.authorize(mode, scope, signer, text, Some{G.Evidence{facts, own, []}}, _ => sign_approved(key, preimage, signed(plan)))

def token(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, +network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(text), 390n), "Oversize ERC-20 request")
    raw : Octets <- Keys.unhex(String.drop(text, 8n))
    accepted : Spend.Accepted<Token.Payment> <- Input.accepted(Spend.Accepted<Token.Payment>, Spend.decide_token(raw, network, signer))
    approve(Token.Payment, mode, signer, key, text, own, network, accepted, Token.signed)

def grant(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, +network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(text), 392n), "Oversize ERC-20 approval")
    raw : Octets <- Keys.unhex(String.drop(text, 10n))
    accepted : Spend.Accepted<Token.Payment> <- Input.accepted(Spend.Accepted<Token.Payment>, Grant.decide(raw, network, signer))
    approve(Token.Payment, mode, signer, key, text, own, network, accepted, Grant.signed)

def vault(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, +network: Intent.Network, +text: String, own: String, +v: Octets, +a: Octets) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(text), 440n), "Oversize vault request")
    raw : Octets <- Keys.unhex(String.drop(text, 8n))
    +s : Octets <- Keys.unhex(String.drop(signer, 2n))
    request : V.Request <- Input.require(V.Request, V.decide(raw, network, s, v, a), "Expected a vault deposit or redemption for your account with distinct vault, asset and signer addresses")
    approve(V.Request, mode, signer, key, text, own, network, V.review(signer, network, s, v, a, request), V.signed(network, s, v))

def swap(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, +network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(text), 757n), "Oversize swap request")
    raw : Octets <- Keys.unhex(String.drop(text, 7n))
    +s : Octets <- Keys.unhex(String.drop(signer, 2n))
    request : Swap.Swap <- Input.require(Swap.Swap, Swap.decide(raw, network, s), "Expected an Ethereum mainnet Uniswap v3 exactInputSingle swap to your account with a 32-bit deadline")
    approve(Swap.Swap, mode, signer, key, text, own, network, Swap.review(signer, s, request), Swap.signed(s))

def deposit(accepted: Spend.Accepted<Intent.Plan>) -> Bool:
  Spend.Accepted{plan, _, _, _, _} = accepted
  Spend.deposit(plan)

def credit(deposit: Bool, signer: String) -> IO(Unit):
  match deposit:
    case True{}: IO.print_err("This payment credits the HyperCore spot account of the signing address: " ++ signer ++ "\nHyperCore holds the amount in escrow if that account is not active yet.")
    case False{}: IO.pure(Unit, Unit{})

def sign(mode: Policy.Mode, +signer: String, key: Maybe<&2, Octets>, +network: Intent.Network, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(String.take(text, 2n), "0x"), "Expected 0x-prefixed transaction hex")
    Input.check(Nat.is_le(String.length(text), 354n), "EIP-1559 transaction exceeds native transfer size limit")
    raw : Octets <- Keys.unhex(String.drop(text, 2n))
    +accepted : Spend.Accepted<Intent.Plan> <- Input.accepted(Spend.Accepted<Intent.Plan>, Spend.decide(raw, network, signer, Deposit.scale()))
    credit(deposit(accepted), signer)
    approve(Intent.Plan, mode, signer, key, text, own, network, Spend.reviewed(accepted), Intent.signed)
