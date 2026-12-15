import Base
import ./chain.bend as C
import bend-mathlib@0.8.0.0/nat.bend as N

def valid(rows: C.History, +tip: Nat) -> Type:
  match rows:
    case Nil{}:
      Unit
    case Con{C.Entry{height, _}, tail}:
      N.le(height, tip) & valid(tail, tip)

law restore:
  for +ids: List<&2, String>
  for +tip: Nat
  for +prior: C.History
  for h: valid(prior, tip)
  {C.rewind(C.apply(ids, 1n+tip, prior), tip) == prior : C.History}

def unchanged(+rows: C.History, +tip: Nat, h: valid(rows, tip)) -> {C.rewind(rows, tip) == rows : C.History}:
  match rows:
    case Nil{}:
      {==}
    case Con{C.Entry{+height, +id}, +tail}:
      (ok, rest) = h
      %Equal.sym(Bool, Nat.is_le(height, tip), True{}, ok) :
        {C.retain(_, C.Entry{height, id}, C.rewind(tail, tip)) == C.Entry{height, id} <> tail : C.History}
      Equal.cong(C.History, C.History, xs => C.Entry{height, id} <> xs, C.rewind(tail, tip), tail, unchanged(tail, tip, rest))

def higher(+n: Nat) -> {Nat.is_le(1n+n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      higher(k)

def restore(ids, tip, prior, h):
  match ids:
    case Nil{}:
      unchanged(prior, tip, h)
    case Con{+id, +tail}:
      %Equal.sym(Bool, Nat.is_le(1n+tip, tip), False{}, higher(tip)) :
        {C.retain(_, C.Entry{1n+tip, id}, C.rewind(C.apply(tail, 1n+tip, prior), tip)) == prior : C.History}
      restore(tail, tip, prior, h)
