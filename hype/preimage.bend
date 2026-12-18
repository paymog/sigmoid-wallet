import Base
import ./intent.bend as Intent

def preimage(~keccak: List<&2, Nat> -> IO(List<&2, Nat>), parts: Intent.Preimage) -> IO(List<&2, Nat>):
  match parts:
    case Intent.End{}:
      IO.pure(List<&2, Nat>, [])
    case Intent.Raw{bytes, rest}:
      do IO<List<&2, Nat>>:
        tail : List<&2, Nat> <- preimage(~keccak, rest)
        return List.append(&2, Nat, bytes, tail)
    case Intent.Hashed{input, rest}:
      do IO<List<&2, Nat>>:
        data : List<&2, Nat> <- preimage(~keccak, input)
        head : List<&2, Nat> <- keccak(data)
        tail : List<&2, Nat> <- preimage(~keccak, rest)
        return List.append(&2, Nat, head, tail)

def digest_parts(~keccak: List<&2, Nat> -> IO(List<&2, Nat>), parts: Intent.Preimage) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    data : List<&2, Nat> <- preimage(~keccak, parts)
    keccak(data)

def digest(~keccak: List<&2, Nat> -> IO(List<&2, Nat>), action: Intent.Action) -> IO(List<&2, Nat>):
  digest_parts(~keccak, Intent.signing(action))
