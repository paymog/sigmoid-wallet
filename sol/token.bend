import Base
import ./build.bend as B
import ./message.bend as M
import bend-kit-int@0.2.0.0/int.bend as Int

type Transfer is Data:
  Checked{payer: B.Bytes, source: B.Bytes, destination: B.Bytes, mint: B.Bytes, owner: B.Bytes, block: B.Bytes, units: B.Bytes, decimals: Nat}

def program() -> B.Bytes:
  [6n,221n,246n,225n,215n,101n,161n,147n,217n,203n,225n,70n,206n,235n,121n,172n,28n,180n,133n,237n,95n,91n,55n,145n,58n,140n,245n,133n,126n,255n,0n,169n]

def message(t: Transfer) -> B.Bytes:
  Checked{payer, source, dest, mint, owner, block, units, decimals} = t
  ix : B.Bytes = 1n <> 5n <> 4n <> 1n <> 3n <> 2n <> 0n <> 10n <> 12n <> List.append(&2, Nat, units, [decimals])
  tail = List.append(&2, Nat, program(), List.append(&2, Nat, block, ix))
  1n <> 0n <> 3n <> 6n <> List.append(&2, Nat, payer, List.append(&2, Nat, source, List.append(&2, Nat, dest, List.append(&2, Nat, mint, List.append(&2, Nat, owner, tail)))))

def valid(raw: B.Bytes, t: Transfer) -> Bool:
  M.same(raw, message(t))

def lines(t: Transfer) -> List<&2, String>:
  Checked{_, source, dest, mint, owner, _, units, decimals} = t
  ["SPL program: " ++ M.address(program()), "Mint: " ++ M.address(mint), "Recipient owner: " ++ M.address(owner),
   "Source: " ++ M.address(source), "Destination: " ++ M.address(dest), "Base units: " ++ Int.U64.show(M.amount.word(units)), "Decimals: " ++ Nat.show(decimals)]

def request(+raw: B.Bytes, +t: Transfer) -> Maybe<&2, M.Request>:
  Checked{payer, _, _, _, _, _, _, _} = t
  Bool.pick(Unit -> Maybe<&2, M.Request>, valid(raw, t), _ => Some{M.Request{raw, M.address(payer), lines(t)}}, _ => None{})(Unit{})

def key(raw: B.Bytes, offset: Nat) -> B.Bytes:
  List.take(&2, Nat, List.drop(&2, Nat, raw, offset), 32n)
