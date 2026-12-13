import Base
import ./bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def Octets() -> Data:
  List<&2, Nat>

def lower(c: U32) -> U32:
  +d = c
  Bool.pick(U32, Bool.and(U32.is_le(65, d), U32.is_le(d, 70)), U32.add(d, 32), d)

def hex_text(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{Chr{c}, tail}:
      SCon{Chr{lower(c)}, hex_text(tail)}

def hex_encode(xs: Octets) -> String:
  Bytes.to_hex(Tx.to_bytes(xs))

def base64_encode(xs: Octets) -> String:
  Bytes.to_base64(Tx.to_bytes(xs))

def guard(ok: Bool, xs: Octets) -> Maybe<&2, Octets>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{xs}

def checked(encode: Octets -> String, +text: String, parsed: Maybe<&1, Bytes.Bytes>) -> Maybe<&2, Octets>:
  match parsed:
    case None{}:
      None{}
    case Some{b}:
      +xs = Tx.of_bytes(b)
      guard(String.eq(text, encode(xs)), xs)

def hex(+s: String) -> Maybe<&2, Octets>:
  +text = hex_text(s)
  checked(hex_encode, text, Bytes.from_hex(text))

def base64(+s: String) -> Maybe<&2, Octets>:
  checked(base64_encode, s, Bytes.from_base64(s))
