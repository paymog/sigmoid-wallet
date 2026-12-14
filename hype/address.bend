import Base
import ../address.bend as Address
import ./intent.bend as Intent

def canonical(+text: String, decoded: Maybe<&2, Address.Octets>) -> Maybe<&2, String>:
  match decoded:
    case None{}:
      None{}
    case Some{bytes}:
      Address.verified.if(String.eq(text, Address.hex.encode(bytes)), text)

def checked(+text: String, size_ok: Bool) -> Maybe<&2, String>:
  match size_ok:
    case False{}:
      None{}
    case True{}:
      canonical(text, Address.hex.decode(text))

def destination(+text: String) -> Maybe<&2, String>:
  checked(text, Nat.is_eq(String.length(text), 42n))

def action(ok: Maybe<&2, String>, mainnet: Bool, amount: String, time: String) -> Result<&1, &1, U32 & String, Intent.Action>:
  match ok:
    case None{}:
      Fail{(1, "Expected a lowercase 0x-prefixed spotSend destination")}
    case Some{text}:
      Intent.from_wire(mainnet, text, amount, time)

def prepare(mainnet: Bool, text: String, amount: String, time: String) -> Result<&1, &1, U32 & String, Intent.Action>:
  action(destination(text), mainnet, amount, time)
