import Base
import ./intent.bend as I
import ./token.bend as T
import ../amount.bend as Amount
import ../amount-word.bend as A
import ../decoding.bend as D
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

def units(xs: I.Octets) -> Word(256n):
  A.from_le(32n, List.reverse(&2, Nat, xs))

def payment(signer: String, chain: I.Octets, asset: String, to: I.Octets, value: I.Octets, gas: I.Octets, cap: I.Octets) -> Maybe<&2, F.Facts>:
  do Maybe<&2, F.Facts>:
    fee : Word(256n) <- Int.Int.checked(256n, Int.Int.mul_ov(256n, False{}, units(gas), units(cap)))
    +net : String = "evm:" ++ Amount.decimal(chain)
    return F.Facts{net, signer, R.Transfer{}, net ++ asset, [F.Payment{"0x" ++ D.hex_encode(to), units(value)}], fee}

def native(signer: String, plan: I.Plan) -> Maybe<&2, F.Facts>:
  I.Plan{_, _, _, transfer} = plan
  I.Transfer{chain, _, _, cap, gas, to, value} = transfer
  payment(signer, chain, ":native", to, value, gas, cap)

def token(signer: String, p: T.Payment) -> Maybe<&2, F.Facts>:
  T.Payment{net, _, _, cap, gas, contract, to, value} = p
  payment(signer, I.chain(net), ":erc20:" ++ D.hex_encode(contract), to, value, gas, cap)
