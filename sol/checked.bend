import Base
import ./token.bend as T
import ./ata.bend as Ata
import ./build.bend as B
import ./message.bend as M
import ./asset.bend as A
import ../input.bend as Input
import bend-kit-int@0.2.0.0/int.bend as Int

def transfer(+payer: B.Bytes, +mint: B.Bytes, +owner: B.Bytes, block: B.Bytes, +units: B.Bytes, decimals: Nat) -> IO(T.Transfer):
  do IO<T.Transfer>:
    Input.check(Bool.not(M.same(payer, owner)) && Bool.not(Int.U64.is_zero(M.amount.word(units))), "Invalid token recipient or amount")
    Input.check(String.eq(M.address(T.program()), A.program()), "Invalid SPL program")
    source : B.Bytes <- Ata.account(payer, mint)
    dest : B.Bytes <- Ata.account(owner, mint)
    return T.Checked{payer, source, dest, mint, owner, block, units, decimals}

def request(+raw: B.Bytes, +payer: B.Bytes) -> IO(M.Request):
  do IO<M.Request>:
    Input.check(Nat.is_eq(List.length(&2, Nat, raw), 246n), "Expected a single SPL TransferChecked")
    decimals : Nat <- Input.require(Nat, List.get(&2, Nat, raw, 245n), "Missing decimals")
    +t : T.Transfer <- transfer(payer, T.key(raw, 100n), T.key(raw, 132n), T.key(raw, 196n), List.take(&2, Nat, List.drop(&2, Nat, raw, 237n), 8n), decimals)
    Input.check(T.valid(raw, t), "Invalid SPL program, accounts or instruction")
    return M.Request{raw, M.address(payer), T.lines(t)}
