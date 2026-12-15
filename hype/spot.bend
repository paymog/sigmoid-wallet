import Base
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

def preimage(parts: Intent.Preimage) -> IO(List<&2, Nat>):
  match parts:
    case Intent.End{}:
      IO.pure(List<&2, Nat>, [])
    case Intent.Raw{bytes, rest}:
      do IO<List<&2, Nat>>:
        tail : List<&2, Nat> <- preimage(rest)
        return List.append(&2, Nat, bytes, tail)
    case Intent.Hashed{input, rest}:
      do IO<List<&2, Nat>>:
        data : List<&2, Nat> <- preimage(input)
        head : List<&2, Nat> <- Keys.keccak(data)
        tail : List<&2, Nat> <- preimage(rest)
        return List.append(&2, Nat, head, tail)

def trim_hex(s: String) -> String:
  match s:
    case SNil{}:
      "0"
    case SCon{'0', t}:
      trim_hex(t)
    case _:
      s

def encode_request(a: Intent.Action, +sig: List<&2, Nat>) -> IO(String):
  do IO<String>:
    Input.check(Nat.is_eq(List.length(&2, Nat, sig), 65n), "Invalid recoverable signature length")
    +j : Nat <- Input.require(Nat, List.get(&2, Nat, sig, 64n), "Missing signature parity")
    Input.check(Nat.is_le(j, 1n), "Invalid signature parity")
    r : String = trim_hex(Keys.hex(List.take(&2, Nat, sig, 32n)))
    s : String = trim_hex(Keys.hex(List.take(&2, Nat, List.drop(&2, Nat, sig, 32n), 32n)))
    return Intent.request(a, r, s, Nat.add(j, 27n))

def submit(key: List<&2, Nat>, +a: Intent.Action) -> IO(Unit):
  do IO<Unit>:
    data : List<&2, Nat> <- preimage(Intent.signing(a))
    h : List<&2, Nat> <- Keys.keccak(data)
    sig : List<&2, Nat> <- Keys.recoverable(key, h)
    output : String <- encode_request(a, sig)
    IO.print(output)

def sign(+mainnet: Bool, mode: Policy.Mode, signer: String, key: List<&2, Nat>, +text: String) -> IO(Unit):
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
    Approval.authorize(mode, Intent.scope(a), signer, text, u => submit(key, a))
