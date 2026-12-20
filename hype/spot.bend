import Base
import ./preimage.bend as Typed
import ./intent.bend as Intent
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ../approval.bend as Approval
import ./policy.bend as Spot
import ../spend/decision.bend as G
import ../spend/facts.bend as F

def trim_hex(s: String) -> String:
  match s:
    case SNil{}:
      "0"
    case SCon{'0', t}:
      trim_hex(t)
    case _:
      s

def encode_request(+sig: List<&2, Nat>, next: String -> String -> Nat -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_eq(List.length(&2, Nat, sig), 65n), "Invalid recoverable signature length")
    +j : Nat <- Input.require(Nat, List.get(&2, Nat, sig, 64n), "Missing signature parity")
    Input.check(Nat.is_le(j, 1n), "Invalid signature parity")
    r : String = trim_hex(Keys.hex(List.take(&2, Nat, sig, 32n)))
    s : String = trim_hex(Keys.hex(List.take(&2, Nat, List.drop(&2, Nat, sig, 32n), 32n)))
    next(r, s, Nat.add(j, 27n))

def sign_parts(key: Maybe<&2, List<&2, Nat>>, parts: Intent.Preimage, next: String -> String -> Nat -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    h : List<&2, Nat> <- Typed.digest_parts(~Keys.keccak, parts)
    secret : List<&2, Nat> <- Keys.unlock(List<&2, Nat>, key)
    sig : List<&2, Nat> <- Keys.recoverable(secret, h)
    encode_request(sig, next)

def authorize(mode: Policy.Mode, +a: Intent.Action, signer: String, text: String, own: String, facts: F.Facts, send: Unit -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    IO.print_err(Intent.review(a))
    Approval.authorize(mode, Intent.scope(a), signer, text, Some{G.Evidence{facts, own, []}}, send)

def sign(+mainnet: Bool, mode: Policy.Mode, +signer: String, key: Maybe<&2, List<&2, Nat>>, +text: String, own: String) -> IO(Unit):
  do IO<Unit>:
    accepted : Spot.Accepted <- Input.accepted(Spot.Accepted, Spot.decide(mainnet, signer, text))
    Spot.route(IO(Unit), accepted,
      a => facts => send => authorize(mode, a, signer, text, own, facts, send),
      parts => next => sign_parts(key, parts, next), output => IO.print(output))
