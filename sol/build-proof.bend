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

def fields(+xs: B.Bytes, +payer: B.Bytes, +recipient: B.Bytes, +block: B.Bytes, value: Int.U64) -> Type:
  +r = List.drop(&2, Nat, xs, 32n)
  +h = List.drop(&2, Nat, List.drop(&2, Nat, r, 32n), 32n)
  {List.take(&2, Nat, xs, 32n) == payer : B.Bytes} &
  {List.take(&2, Nat, r, 32n) == recipient : B.Bytes} &
  {List.take(&2, Nat, h, 32n) == block : B.Bytes} &
  {List.drop(&2, Nat, h, 32n) == 1n <> 2n <> 2n <> 0n <> 1n <> 12n <> 2n <> 0n <> 0n <> 0n <> List.append(&2, Nat, B.little(value), []) : B.Bytes}

law native_fields:
  for +payer: B.Bytes
  for +recipient: B.Bytes
  for +block: B.Bytes
  for +value: Int.U64
  for +p: {List.length(&2, Nat, payer) == 32n : Nat}
  for +r: {List.length(&2, Nat, recipient) == 32n : Nat}
  for +h: {List.length(&2, Nat, block) == 32n : Nat}
  {Wire.unsigned(B.unsigned(B.message(payer, recipient, block, value))) == Done{B.message(payer, recipient, block, value)} : Result<&2, &2, String, B.Bytes>} &
  fields(List.drop(&2, Nat, B.message(payer, recipient, block, value), 4n), payer, recipient, block, value)

def take(+x: B.Bytes, +y: B.Bytes, n: {List.length(&2, Nat, x) == 32n : Nat}) -> {List.take(&2, Nat, List.append(&2, Nat, x, y), 32n) == x : B.Bytes}:
  %n : {List.take(&2, Nat, List.append(&2, Nat, x, y), _) == x : B.Bytes}
  P.append.take(x, y)

def drop(+x: B.Bytes, +y: B.Bytes, n: {List.length(&2, Nat, x) == 32n : Nat}) -> {List.drop(&2, Nat, List.append(&2, Nat, x, y), 32n) == y : B.Bytes}:
  %n : {List.drop(&2, Nat, List.append(&2, Nat, x, y), _) == y : B.Bytes}
  P.append.drop(x, y)

def native_fields(payer, recipient, block, value, p, r, h):
  +ix = B.instruction(value)
  +b = List.append(&2, Nat, block, ix)
  +program = List.append(&2, Nat, List.replicate(Nat, 32n, 0n), b)
  +dest = List.append(&2, Nat, recipient, program)
  +all = List.append(&2, Nat, payer, dest)
  +rest = List.drop(&2, Nat, all, 32n)
  +after = List.drop(&2, Nat, dest, 32n)
  +rt : {rest == dest : B.Bytes} = drop(payer, dest, p)
  dest_ok : {List.take(&2, Nat, rest, 32n) == recipient : B.Bytes} = (%Equal.sym(B.Bytes, rest, dest, rt) : {List.take(&2, Nat, _, 32n) == recipient : B.Bytes}; take(recipient, program, r))
  +tail = List.drop(&2, Nat, List.drop(&2, Nat, rest, 32n), 32n)
  +right : {tail == b : B.Bytes} =
    (%Equal.sym(B.Bytes, rest, dest, rt) : {List.drop(&2, Nat, List.drop(&2, Nat, _, 32n), 32n) == b : B.Bytes};
     %Equal.sym(B.Bytes, after, program, drop(recipient, program, r)) : {List.drop(&2, Nat, _, 32n) == b : B.Bytes}; P.append.drop(List.replicate(Nat, 32n, 0n), b))
  hash_ok : {List.take(&2, Nat, tail, 32n) == block : B.Bytes} = (%Equal.sym(B.Bytes, tail, b, right) : {List.take(&2, Nat, _, 32n) == block : B.Bytes}; take(block, ix, h))
  end : {List.drop(&2, Nat, tail, 32n) == ix : B.Bytes} = (%Equal.sym(B.Bytes, tail, b, right) : {List.drop(&2, Nat, _, 32n) == ix : B.Bytes}; drop(block, ix, h))
  projected : fields(List.drop(&2, Nat, all, 0n), payer, recipient, block, value) =
    (%Equal.sym(B.Bytes, List.drop(&2, Nat, all, 0n), all, P.append.drop([], all)) : fields(_, payer, recipient, block, value);
     (take(payer, dest, p), (dest_ok, (hash_ok, end))))
  ({==}, projected)
