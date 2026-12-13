import Base

def Octets() -> Data:
  List<&2, Nat>

def list_packet(short: Bool, size: Nat, payload: Octets) -> Octets:
  match short:
    case True{}:
      2n <> Nat.add(192n, size) <> payload
    case False{}:
      2n <> 248n <> size <> payload

# The caller bounds the unsigned payload to 173 bytes and the signature to 67 bytes.
def packet(+payload: Octets) -> Octets:
  +size = List.length(&2, Nat, payload)
  list_packet(Nat.is_lt(size, 56n), size, payload)

def signed_packet(payload: Octets, sig: Octets) -> Octets:
  packet(List.append(&2, Nat, payload, sig))

def trim_zero(+xs: Octets) -> Octets:
  match xs:
    case Con{0n, tail}:
      trim_zero(tail)
    case _:
      xs

def scalar(+xs: Octets) -> Octets:
  match xs:
    case Con{b, Nil{}}:
      Bool.pick(Octets, Nat.is_lt(b, 128n), xs, 129n <> xs)
    case _:
      Nat.add(128n, List.length(&2, Nat, xs)) <> xs

def signature_fields(parity: Octets, r: Octets, s: Octets) -> Maybe<&2, Octets>:
  match parity:
    case Con{0n, Nil{}}:
      Some{128n <> List.append(&2, Nat, scalar(trim_zero(r)), scalar(trim_zero(s)))}
    case Con{1n, Nil{}}:
      Some{1n <> List.append(&2, Nat, scalar(trim_zero(r)), scalar(trim_zero(s)))}
    case _:
      None{}

def signature(+compact: Octets) -> Maybe<&2, Octets>:
  +tail : Octets = List.drop(&2, Nat, compact, 32n)
  signature_fields(List.drop(&2, Nat, tail, 32n), List.take(&2, Nat, compact, 32n), List.take(&2, Nat, tail, 32n))
