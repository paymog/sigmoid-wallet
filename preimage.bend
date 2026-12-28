import Base

# Each Hashed segment supplies the Keccak-256 of its input to the enclosing preimage.
type Preimage is Data:
  End{}
  Raw{bytes: List<&2, Nat>, rest: Preimage}
  Hashed{input: Preimage, rest: Preimage}

def preimage(~keccak: List<&2, Nat> -> IO(List<&2, Nat>), parts: Preimage) -> IO(List<&2, Nat>):
  match parts:
    case End{}:
      IO.pure(List<&2, Nat>, [])
    case Raw{bytes, rest}:
      do IO<List<&2, Nat>>:
        tail : List<&2, Nat> <- preimage(~keccak, rest)
        return List.append(&2, Nat, bytes, tail)
    case Hashed{input, rest}:
      do IO<List<&2, Nat>>:
        data : List<&2, Nat> <- preimage(~keccak, input)
        head : List<&2, Nat> <- keccak(data)
        tail : List<&2, Nat> <- preimage(~keccak, rest)
        return List.append(&2, Nat, head, tail)

def digest_parts(~keccak: List<&2, Nat> -> IO(List<&2, Nat>), parts: Preimage) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    data : List<&2, Nat> <- preimage(~keccak, parts)
    keccak(data)
