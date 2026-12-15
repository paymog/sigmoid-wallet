import Base
import ./returned.bend as R
import ./message.bend as M
import ./build.bend as B
import ./instruction-proof.bend as I
import ./PROOF.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

law saved_message:
  for +saved: B.Bytes
  for +signature: B.Bytes
  for +raw: B.Bytes
  for size: {List.length(&2, Nat, signature) == 64n : Nat}
  for ok: {R.matches(saved, signature, raw) == True{} : Bool}
  {List.drop(&2, Nat, raw, 65n) == saved : B.Bytes}

def saved_message(saved, signature, raw, size, ok):
  +body = List.append(&2, Nat, signature, saved)
  %I.lists.equal(1n <> body, raw, ok) : {List.drop(&2, Nat, _, 65n) == saved : B.Bytes}
  %size : {List.drop(&2, Nat, body, _) == saved : B.Bytes}
  P.append.drop(signature, saved)

def refl(+xs: B.Bytes) -> {M.same(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{a, tail}:
      %N.is_eq_refl_sym(a) : {Bool.and(_, M.same(tail, tail)) == True{} : Bool}
      refl(tail)

law accepts_return:
  for +saved: B.Bytes
  for +signature: B.Bytes
  {R.matches(saved, signature, 1n <> List.append(&2, Nat, signature, saved)) == True{} : Bool}

def accepts_return(saved, signature):
  refl(1n <> List.append(&2, Nat, signature, saved))
