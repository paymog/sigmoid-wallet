import Base
import ../preimage.bend as Tree
import ../address.bend as Hex
import ./address.bend as Address
import ./intent.bend as Intent
import ./LAWS.bend as Laws
import ./PROOF.bend as Proof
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
def signed_destination(p: Tree.Preimage) -> Maybe<&2, Hex.Octets>:
  match p:
    case Tree.Raw{_, Tree.Hashed{_, Tree.Hashed{Tree.Hashed{_, Tree.Hashed{_, Tree.Hashed{Tree.Raw{bytes, Tree.End{}}, _}}}, Tree.End{}}}}:
      Some{bytes}
    case _:
      None{}

def prepared(-original: String, result: Result<&1, &1, U32 & String, Intent.Action>) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{Intent.SpotSend{+mainnet, +text, +amount, +time}}:
      &bytes: Hex.Octets ->
      {text == original : String} &
      {Hex.hex.decode(original) == Some{bytes} : Maybe<&2, Hex.Octets>} &
      {Intent.review(Intent.SpotSend{mainnet, text, amount, time}) == Laws.display_spec(mainnet, text, amount, time) : String} &
      {signed_destination(Intent.signing(Intent.SpotSend{mainnet, text, amount, time})) == Some{Intent.ascii(text)} : Maybe<&2, Hex.Octets>}

def positive(+original: String, +text: String, +amount: String, +time: Int.U64, zero: Bool, mainnet: Bool, proof: destination.ok(original, Hex.hex.decode(original), Some{text})) -> prepared(original, Intent.positive_time(zero, mainnet, text, amount, time)):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      (bytes, (same, decoded)) = proof
      (bytes, (same, (decoded, (Proof.displayed(mainnet, text, amount, time), {==}))))

def timed(+original: String, +text: String, +amount: String, parsed: Maybe<&2, Int.U64>, mainnet: Bool, proof: destination.ok(original, Hex.hex.decode(original), Some{text})) -> prepared(original, Intent.checked_time(parsed, mainnet, text, amount)):
  match parsed:
    case None{}:
      Unit{}
    case Some{+time}:
      positive(original, text, amount, time, Int.U64.is_zero(time), mainnet, proof)

def action(+original: String, +ok: Maybe<&2, String>, +amount: String, time: String, mainnet: Bool, proof: destination.ok(original, Hex.hex.decode(original), ok)) -> prepared(original, Address.action(ok, mainnet, amount, time)):
  match ok:
    case None{}:
      Unit{}
    case Some{text}:
      timed(original, text, amount, Int.U64.read(time), mainnet, proof)

law reviewed_recipient:
  for mainnet: Bool
  for +destination: String
  for +amount: String
  for time: String
  prepared(destination, Address.prepare(mainnet, destination, amount, time))

def reviewed_recipient(mainnet, destination, amount, time):
  action(destination, Address.destination(destination), amount, time, mainnet, checked(destination, Nat.is_eq(String.length(destination), 42n)))

def uppercase_vector() -> {Address.destination("0x00000000000000000000000000000000000000FF") == None{} : Maybe<&2, String>}:
  {==}

def lowercase_vector() -> {Address.destination("0x00000000000000000000000000000000000000ff") == Some{"0x00000000000000000000000000000000000000ff"} : Maybe<&2, String>}:
  {==}
