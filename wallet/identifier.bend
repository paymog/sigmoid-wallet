import Base

def identifier(text: String) -> Bool:
  match text:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, rest}:
      digit = U32.is_le(48, c) && U32.is_le(c, 57)
      lower = U32.is_le(97, c) && U32.is_le(c, 122)
      upper = U32.is_le(65, c) && U32.is_le(c, 90)
      (digit || lower || upper || U32.is_eq(c, 45) || U32.is_eq(c, 95)) && identifier(rest)

def public(+text: String, limit: Nat) -> Bool:
  Bool.not(String.eq(text, "") || String.starts_with(text, "xprv") || String.starts_with(text, "tprv")) && Nat.is_le(String.length(text), limit) && identifier(text)
