import Base
import ./intent.bend as I
import ./wire.bend as W
import ./review-field.bend as F
import ../amount.bend as Amount
import ../decoding.bend as D

def join(a: I.Octets, b: I.Octets) -> I.Octets:
  List.append(&2, Nat, a, b)

def address(x: I.Octets, rest: I.Octets) -> I.Octets:
  join(List.replicate(Nat, 12n, 0n), join(x, rest))

# Payloads of 256 to 511 bytes need a second length byte.
def packet(+xs: I.Octets) -> I.Octets:
  2n <> 249n <> 1n <> Nat.sub(List.length(&2, Nat, xs), 256n) <> xs

# Candidates only. Callers compare every byte with the rebuilt request.
def split(+xs: I.Octets, +n: Nat) -> I.Field:
  I.Field{List.take(&2, Nat, xs, n), List.drop(&2, Nat, xs, n)}

def tagged(small: Bool, tag: Nat, rest: I.Octets) -> I.Field:
  match small:
    case True{}: I.Field{[tag], rest}
    case False{}: split(rest, Nat.sub(tag, 128n))

def scalar(xs: I.Octets) -> I.Field:
  match xs:
    case Nil{}: I.Field{[], []}
    case +tag <> rest: tagged(Nat.is_lt(tag, 128n), tag, rest)

def integer(+xs: I.Octets, width: Nat) -> Bool:
  +word = F.pad(xs)
  Nat.is_le(List.length(&2, Nat, xs), width) && (F.sized(word, 32n) && I.equal_bytes(W.trim_zero(word), xs))

def fees(+n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets) -> Bool:
  sizes = (integer(n, 8n) && integer(t, 32n)) && (integer(c, 32n) && integer(g, 8n))
  sizes && (I.ordered(n, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]) && (I.ordered(t, c) && I.ordered([82n, 8n], g)))

def token(+x: I.Octets) -> Bool:
  F.sized(x, 20n) && (Bool.not(I.equal_bytes(x, List.replicate(Nat, 20n, 0n))) && F.decoded(x, D.hex(D.hex_encode(x))))

def pair(+s: I.Octets, +a: I.Octets, +b: I.Octets) -> Bool:
  (token(a) && token(b)) && (Bool.not(I.equal_bytes(a, b)) && (F.sized(s, 20n) && Bool.not(I.equal_bytes(s, List.replicate(Nat, 20n, 0n)))))

def gas(n: I.Octets, t: I.Octets, c: I.Octets, g: I.Octets, tail: List<&2, String>) -> List<&2, String>:
  ("Nonce: " ++ Amount.decimal(F.pad(n))) <> ("Gas limit: " ++ Amount.decimal(F.pad(g))) <>
  ("Max priority fee (wei/gas): " ++ Amount.decimal(F.pad(t))) <> ("Max fee (wei/gas): " ++ Amount.decimal(F.pad(c))) <> tail
