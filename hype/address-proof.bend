import Base
import ../address.bend as Hex
import ./address.bend as Address
import ./intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int

def destination.ok(-input: String, -decoded: Maybe<&2, Hex.Octets>, result: Maybe<&2, String>) -> Type:
  match result:
    case None{}:
      Unit
    case Some{text}:
      &bytes: Hex.Octets -> {text == input : String} & {decoded == Some{bytes} : Maybe<&2, Hex.Octets>}

def canonical.if(+text: String, +bytes: Hex.Octets, ok: Bool) -> destination.ok(text, Some{bytes}, Hex.verified.if(ok, text)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      (bytes, ({==}, {==}))

def canonical(+text: String, +decoded: Maybe<&2, Hex.Octets>) -> destination.ok(text, decoded, Address.canonical(text, decoded)):
  match decoded:
    case None{}:
      Unit{}
    case Some{bytes}:
      canonical.if(text, bytes, String.eq(text, Hex.hex.encode(bytes)))

def checked(+text: String, size_ok: Bool) -> destination.ok(text, Hex.hex.decode(text), Address.checked(text, size_ok)):
  match size_ok:
    case False{}:
      Unit{}
    case True{}:
      canonical(text, Hex.hex.decode(text))

# The EIP-712 destination is a string, so the signed hash input is its ASCII text.
def signed_destination(p: Intent.Preimage) -> Maybe<&2, Hex.Octets>:
  match p:
    case Intent.Raw{_, Intent.Hashed{_, Intent.Hashed{Intent.Hashed{_, Intent.Hashed{_, Intent.Hashed{Intent.Raw{bytes, Intent.End{}}, _}}}, Intent.End{}}}}:
      Some{bytes}
    case _:
      None{}

def prepared(-original: String, result: Result<&1, &1, U32 & String, Intent.Action>) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{Intent.SpotSend{+text, +amount, +time}}:
      &bytes: Hex.Octets ->
      {text == original : String} &
      {Hex.hex.decode(original) == Some{bytes} : Maybe<&2, Hex.Octets>} &
      {Intent.review(Intent.SpotSend{text, amount, time}) == "HyperCore Testnet: send " ++ amount ++ " HYPE to " ++ text ++ "  nonce: " ++ Int.U64.show(time) : String} &
      {signed_destination(Intent.signing(Intent.SpotSend{text, amount, time})) == Some{Intent.ascii(text)} : Maybe<&2, Hex.Octets>}

def positive(+original: String, +text: String, +amount: String, +time: Int.U64, zero: Bool, proof: destination.ok(original, Hex.hex.decode(original), Some{text})) -> prepared(original, Intent.positive_time(zero, text, amount, time)):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      (bytes, (same, decoded)) = proof
      (bytes, (same, (decoded, ({==}, {==}))))

def timed(+original: String, +text: String, +amount: String, parsed: Maybe<&2, Int.U64>, proof: destination.ok(original, Hex.hex.decode(original), Some{text})) -> prepared(original, Intent.checked_time(parsed, text, amount)):
  match parsed:
    case None{}:
      Unit{}
    case Some{+time}:
      positive(original, text, amount, time, Int.U64.is_zero(time), proof)

def action(+original: String, +ok: Maybe<&2, String>, +amount: String, time: String, proof: destination.ok(original, Hex.hex.decode(original), ok)) -> prepared(original, Address.action(ok, amount, time)):
  match ok:
    case None{}:
      Unit{}
    case Some{text}:
      timed(original, text, amount, Int.U64.read(time), proof)

law reviewed_recipient:
  for +destination: String
  for +amount: String
  for time: String
  prepared(destination, Address.prepare(destination, amount, time))

def reviewed_recipient(destination, amount, time):
  action(destination, Address.destination(destination), amount, time, checked(destination, Nat.is_eq(String.length(destination), 42n)))

def uppercase_vector() -> {Address.destination("0x00000000000000000000000000000000000000FF") == None{} : Maybe<&2, String>}:
  {==}

def lowercase_vector() -> {Address.destination("0x00000000000000000000000000000000000000ff") == Some{"0x00000000000000000000000000000000000000ff"} : Maybe<&2, String>}:
  {==}
