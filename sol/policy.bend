import Base
import ./build.bend as B
import ./message.bend as M
import ./token.bend as T
import ../amount-word.bend as Amount
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

# Both message formats require one signature and exclude compute-budget instructions.
def fee() -> Word(256n):
  Int.Int.bits(256n, 5000n)

def payment(key: B.Bytes, units: B.Bytes) -> F.Payment:
  F.Payment{M.address(key), Amount.join(64n, 192n, Amount.from_le(8n, units), Word.zero(192n))}

def payments(rows: List<&2, M.Transfer>) -> List<&2, F.Payment>:
  match rows:
    case Nil{}:
      []
    case M.Transfer{key, units} <> rest:
      payment(key, units) <> payments(rest)

def native(+network: String, signer: String, rows: List<&2, M.Transfer>) -> F.Facts:
  F.Facts{network, signer, R.Transfer{}, network ++ ":native", payments(rows), fee()}

def spl(+network: String, signer: String, t: T.Transfer) -> F.Facts:
  T.Checked{_, _, _, mint, owner, _, units, _} = t
  F.Facts{network, signer, R.Transfer{}, network ++ (":spl:" ++ M.address(mint)), [payment(owner, units)], fee()}
