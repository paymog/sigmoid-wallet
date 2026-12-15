import Base

type Entry is Data:
  Entry{height: Nat, txid: String}

def History() -> Data:
  List<&2, Entry>

def apply(ids: List<&2, String>, +height: Nat, prior: History) -> History:
  match ids:
    case Nil{}:
      prior
    case Con{id, tail}:
      Entry{height, id} <> apply(tail, height, prior)

def retain(keep: Bool, item: Entry, rest: History) -> History:
  match keep:
    case True{}:
      item <> rest
    case False{}:
      rest

def rewind(rows: History, +ancestor: Nat) -> History:
  match rows:
    case Nil{}:
      []
    case Con{Entry{+height, id}, tail}:
      retain(Nat.is_le(height, ancestor), Entry{height, id}, rewind(tail, ancestor))
