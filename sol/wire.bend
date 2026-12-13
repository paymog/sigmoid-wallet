import Base

def skip.empty(n: Nat, xs: List<&2, Nat>) -> Result<&2, &2, String, List<&2, Nat>>:
  match n xs:
    case _ Nil{}:
      Fail{"Truncated Solana transaction"}
    case 0n Con{h, rest}:
      Done{h <> rest}
    case 1n+p Con{0n, rest}:
      skip.empty(p, rest)
    case 1n+p Con{1n+nonzero, _}:
      Fail{"Expected an empty Solana signature slot"}

def unsigned(raw: List<&2, Nat>) -> Result<&2, &2, String, List<&2, Nat>>:
  match raw:
    case Con{1n, tail}:
      skip.empty(64n, tail)
    case Nil{}:
      Fail{"Expected one Solana transaction signature slot"}
    case Con{0n, _}:
      Fail{"Expected one Solana transaction signature slot"}
    case Con{2n+other, _}:
      Fail{"Expected one Solana transaction signature slot"}

def insert.checked(size_ok: Bool, signature: List<&2, Nat>, message: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  match size_ok:
    case True{}:
      Some{1n <> List.append(&2, Nat, signature, message)}
    case False{}:
      None{}

def insert(+signature: List<&2, Nat>, message: List<&2, Nat>) -> Maybe<&2, List<&2, Nat>>:
  insert.checked(Nat.is_eq(List.length(&2, Nat, signature), 64n), signature, message)
