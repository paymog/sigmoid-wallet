import Base
import ./wire.bend as Wire

def size(+payload: Wire.Octets, +sig: Wire.Octets) -> Nat:
  Nat.add(List.length(&2, Nat, payload), List.length(&2, Nat, sig))

def header(short: Bool, n: Nat) -> Wire.Octets:
  match short:
    case True{}:
      [2n, 192n+n]
    case False{}:
      [2n, 248n, n]

def observe(+header_width: Nat, +unsigned_width: Nat, +raw: Wire.Octets) -> Wire.Octets & (Wire.Octets & Wire.Octets):
  +body = List.drop(&2, Nat, raw, header_width)
  (List.take(&2, Nat, raw, header_width), (List.take(&2, Nat, body, unsigned_width), List.drop(&2, Nat, body, unsigned_width)))

# On the one-byte RLP length domain, the signed envelope has the correct header and exactly the original field bytes followed by the signature.
law adds_signature:
  for +payload: Wire.Octets
  for +sig: Wire.Octets
  for -fits: {Nat.is_lt(size(payload, sig), 256n) == True{} : Bool}
  {observe(List.length(&2, Nat, header(Nat.is_lt(size(payload, sig), 56n), size(payload, sig))), List.length(&2, Nat, payload), Wire.signed_packet(payload, sig)) == (header(Nat.is_lt(size(payload, sig), 56n), size(payload, sig)), (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
