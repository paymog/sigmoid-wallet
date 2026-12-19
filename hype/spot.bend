import Base
import ./preimage.bend as Typed
import ./amount.bend as Amount
import ./intent.bend as Intent
import ./address.bend as Address
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ../approval.bend as Approval
import bend-kit-int@0.2.0.0/int.bend as Int

def field(xs: List<&2, Input.SpotField>, +name: String) -> IO(String):
  Input.require(String, Input.spot_field(xs, name), "Missing spotSend field: " ++ name)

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

def sign(+mainnet: Bool, mode: Policy.Mode, signer: String, key: Maybe<&2, List<&2, Nat>>, +text: String) -> IO(Unit):
  do IO<Unit>:
    +xs : List<&2, Input.SpotField> <- Input.require(List<&2, Input.SpotField>, Input.spot_json(text), "Invalid spotSend JSON object")
    kind : String <- field(xs, "type")
    Input.check(String.eq(kind, Intent.action_kind()), "Expected spotSend action")
    chain : String <- field(xs, "hyperliquidChain")
    Input.check(String.eq(chain, Intent.chain(mainnet)), "Expected HyperCore " ++ Intent.chain(mainnet) ++ " action")
    cid : String <- field(xs, "signatureChainId")
    Input.check(String.eq(cid, Intent.chain_id()), "Expected signatureChainId " ++ Intent.chain_id())
    asset : String <- field(xs, "token")
    Input.check(String.eq(asset, Intent.token(mainnet)), "Expected the HyperCore " ++ Intent.chain(mainnet) ++ " HYPE token")
    +dest : String <- field(xs, "destination")
    +amount : String <- field(xs, "amount")
    units : Int.U64 <- Amount.parse(amount)
    Input.check(Bool.not(Int.U64.is_zero(units)), "HYPE amount must be positive")
    +time : String <- field(xs, "time")
    Input.check(Amount.digits(time), "Expected a positive integer timestamp in milliseconds")
    +a : Intent.Action <- IO.pass(Intent.Action, Address.prepare(mainnet, dest, amount, time))
    IO.print_err(Intent.review(a))
    Approval.authorize(mode, Intent.scope(a), signer, text, None{}, u =>
      Intent.exchange(IO(Unit), a, parts => next => sign_parts(key, parts, next), output => IO.print(output)))
