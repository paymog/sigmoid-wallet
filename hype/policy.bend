import Base
import ./intent.bend as I
import ./amount.bend as A
import ../amount-word.bend as W
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

def units(amount: Int.U64) -> Word(256n):
  Int.U64{lo} = amount
  W.join(64n, 192n, lo, Word.zero(192n))

def facts(+mainnet: Bool, signer: String, dest: String, amount: Int.U64) -> F.Facts:
  +net = Bool.pick(String, mainnet, "hype:mainnet", "hype:testnet")
  asset = net ++ ":spot:" ++ String.drop(I.token(mainnet), 7n)
  F.Facts{net, signer, R.Transfer{}, asset, [F.Payment{dest, units(amount)}], Word.zero(256n)}

def payment(-T: Type, parsed: Maybe<&2, Int.U64>, mainnet: Bool, signer: String, dest: String, reject: String -> T, admit: F.Facts -> T) -> T:
  match parsed:
    case None{}:
      reject(A.error())
    case Some{+amount}:
      Bool.pick(Unit -> T, Int.U64.is_zero(amount), _ => reject("HYPE amount must be positive"), _ => admit(facts(mainnet, signer, dest, amount)))(Unit{})

def route(-T: Type, +a: I.Action, signer: String, reject: String -> T, gate: F.Facts -> (Unit -> T) -> T,
    provider: I.Preimage -> (String -> String -> Nat -> T) -> T, emit: String -> T) -> T:
  I.SpotSend{mainnet, dest, amount, _} = a
  payment(T, A.decode(amount), mainnet, signer, dest, reject, f => gate(f)(_ => I.exchange(T, a, provider, emit)))
