import Base
import ./message.bend as M
import ./build.bend as B

def matches(saved: B.Bytes, sig: B.Bytes, raw: B.Bytes) -> Bool:
  M.same(1n <> List.append(&2, Nat, sig, saved), raw)
