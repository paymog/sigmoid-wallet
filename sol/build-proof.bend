import Base
import ./build.bend as B
import ./wire.bend as Wire
import ./PROOF.bend as P
import bend-kit-int@0.2.0.0/int.bend as Int

law separate_approvals:
  for +selected: Bool
  for +reviewed: Bool
  {String.eq(B.scope(selected), B.scope(reviewed)) == Bool.pick(Bool, selected, reviewed, Bool.not(reviewed)) : Bool}

def separate_approvals(selected, reviewed):
  match selected reviewed:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}


def take(+x: B.Bytes, +y: B.Bytes, n: {List.length(&2, Nat, x) == 32n : Nat}) -> {List.take(&2, Nat, List.append(&2, Nat, x, y), 32n) == x : B.Bytes}:
  %n : {List.take(&2, Nat, List.append(&2, Nat, x, y), _) == x : B.Bytes}
  P.append.take(x, y)

def drop(+x: B.Bytes, +y: B.Bytes, n: {List.length(&2, Nat, x) == 32n : Nat}) -> {List.drop(&2, Nat, List.append(&2, Nat, x, y), 32n) == y : B.Bytes}:
  %n : {List.drop(&2, Nat, List.append(&2, Nat, x, y), _) == y : B.Bytes}
  P.append.drop(x, y)

