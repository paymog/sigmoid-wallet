import Base
import ./token.bend as T
import ./build.bend as B
import ./message.bend as M
import ./instruction-proof.bend as I
import ./returned-proof.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

def agreement(input: B.Bytes, +t: T.Transfer) -> Type:
  T.Checked{payer, +source, +destination, +mint, +owner, block, +units, +scale} = t
  ix : B.Bytes = 1n <> 5n <> 4n <> 1n <> 3n <> 2n <> 0n <> 10n <> 12n <> List.append(&2, Nat, units, [scale])
  suffix = List.append(&2, Nat, owner, List.append(&2, Nat, T.program(), List.append(&2, Nat, block, ix)))
  keys = List.append(&2, Nat, payer, List.append(&2, Nat, source, List.append(&2, Nat, destination, List.append(&2, Nat, mint, suffix))))
  {input == (1n <> 0n <> 3n <> 6n <> keys) : B.Bytes} &
  {T.lines(t) == ["SPL program: " ++ M.address(T.program()), "Mint: " ++ M.address(mint), "Recipient owner: " ++ M.address(owner),
   "Source: " ++ M.address(source), "Destination: " ++ M.address(destination), "Base units: " ++ Int.U64.show(M.amount.word(units)), "Decimals: " ++ Nat.show(scale)] : List<&2, String>}

law checked_transfer:
  for +input: B.Bytes
  for +t: T.Transfer
  for ok: {T.valid(input, t) == True{} : Bool}
  agreement(input, t)

def checked_transfer(input, t, ok):
  T.Checked{_, _, _, _, _, _, _, _} = t
  (I.lists.equal(input, T.message(t), ok), {==})

law accepts_checked:
  for +t: T.Transfer
  {T.valid(T.message(t), t) == True{} : Bool}

def accepts_checked(t):
  R.refl(T.message(t))
