import Base
import ./bitcoin/address.bend as Bitcoin
import ./bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def Octets() -> Data:
  List<&2, Nat>

def verified.if(ok: Bool, text: String) -> Maybe<&2, String>:
  match ok:
    case True{}:
      Some{text}
    case False{}:
      None{}

def verified(expected: Octets, text: String, decoded: Maybe<&2, Octets>) -> Maybe<&2, String>:
  match decoded:
    case None{}:
      None{}
    case Some{actual}:
      verified.if(Bitcoin.same(expected, actual), text)

def hex.bytes(decoded: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, Octets>:
  match decoded:
    case None{}:
      None{}
    case Some{b}:
      Some{Tx.of_bytes(b)}

def hex.decode(text: String) -> Maybe<&2, Octets>:
  match text:
    case SCon{'0', SCon{'x', tail}}:
      hex.bytes(Bytes.from_hex(tail))
    case _:
      None{}

def hex.encode(xs: Octets) -> String:
  "0x" ++ Bytes.to_hex(Tx.to_bytes(xs))
