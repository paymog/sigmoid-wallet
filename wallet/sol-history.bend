import Base

def exhausted(limit: Nat, rows: List<&2, String>) -> Bool:
  match limit rows:
    case 0n _:
      False{}
    case 1n+_ Nil{}:
      True{}
    case 1n+k Con{_, tail}:
      exhausted(k, tail)

def complete(first: Nat, limit: Nat, rows: List<&2, String>) -> Bool:
  match first:
    case 0n:
      exhausted(limit, rows)
    case 1n+_:
      False{}
