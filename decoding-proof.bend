import Base
import ./decoding.bend as D
import ./bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/string.bend as S

def OnSome(-A: Data, r: Maybe<&2, A>, P: A -> Type) -> Type:
  match r:
    case None{}:
      Unit
    case Some{x}:
      P(x)

def evidence(-A: Data, -P: A -> Type, +r: Maybe<&2, A>, +x: A, h: {r == Some{x} : Maybe<&2, A>}, proof: OnSome(A, r, P)) -> P(x):
  move : OnSome(A, r, P) -> P(x) =
    (%Equal.sym(Maybe<&2, A>, r, Some{x}, h) : (OnSome(A, _, P) -> P(x)); v => v)
  move(proof)

def guard_reencodes(~encode: D.Octets -> String, +text: String, +xs: D.Octets, +ok: Bool, h: {String.eq(text, encode(xs)) == ok : Bool}) -> OnSome(D.Octets, D.guard(ok, xs), v => {text == encode(v) : String}):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      S.eq_of_eq_true(text, encode(xs), h)

def checked_reencodes(~encode: D.Octets -> String, +text: String, parsed: Maybe<&1, Bytes.Bytes>) -> OnSome(D.Octets, D.checked(encode, text, parsed), v => {text == encode(v) : String}):
  match parsed:
    case None{}:
      Unit{}
    case Some{b}:
      +xs = Tx.of_bytes(b)
      guard_reencodes(~encode, text, xs, String.eq(text, encode(xs)), {==})

def base64_reencodes(+s: String, +xs: D.Octets, accepted: {D.base64(s) == Some{xs} : Maybe<&2, D.Octets>}) -> {s == D.base64_encode(xs) : String}:
  evidence(D.Octets, v => {s == D.base64_encode(v) : String}, D.base64(s), xs, accepted, checked_reencodes(~D.base64_encode, s, Bytes.from_base64(s)))

def hex_reencodes(+s: String, +xs: D.Octets, accepted: {D.hex(s) == Some{xs} : Maybe<&2, D.Octets>}) -> {D.hex_text(s) == D.hex_encode(xs) : String}:
  +text = D.hex_text(s)
  evidence(D.Octets, v => {text == D.hex_encode(v) : String}, D.hex(s), xs, accepted, checked_reencodes(~D.hex_encode, text, Bytes.from_hex(text)))

def base64_unique(+s: String, +t: String, +xs: D.Octets, a: {D.base64(s) == Some{xs} : Maybe<&2, D.Octets>}, b: {D.base64(t) == Some{xs} : Maybe<&2, D.Octets>}) -> {s == t : String}:
  Equal.trans(String, s, D.base64_encode(xs), t, base64_reencodes(s, xs, a), Equal.sym(String, t, D.base64_encode(xs), base64_reencodes(t, xs, b)))

def hex_unique(+s: String, +t: String, +xs: D.Octets, a: {D.hex(s) == Some{xs} : Maybe<&2, D.Octets>}, b: {D.hex(t) == Some{xs} : Maybe<&2, D.Octets>}) -> {D.hex_text(s) == D.hex_text(t) : String}:
  Equal.trans(String, D.hex_text(s), D.hex_encode(xs), D.hex_text(t), hex_reencodes(s, xs, a), Equal.sym(String, D.hex_text(t), D.hex_encode(xs), hex_reencodes(t, xs, b)))

def mixed_case_hex() -> {D.hex("0aBf") == Some{[10n, 191n]} : Maybe<&2, D.Octets>}:
  {==}

def padded_base64() -> {D.base64("Zg==") == Some{[102n]} : Maybe<&2, D.Octets>}:
  {==}

def rejects_base64_pad_bits() -> {D.base64("Zh==") == None{} : Maybe<&2, D.Octets>}:
  {==}
