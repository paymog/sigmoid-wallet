import Base
import ./intent.bend as I
import ./token.bend as T
import ./policy.bend as S
import ./parse-proof.bend as P
import ./signing-proof.bend as Sign
import ./LAWS.bend as L
import ../amount.bend as Amount
import ../decoding.bend as D
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

def expected(signer: String, +net: String, suffix: String, to: I.Octets, amount: I.Octets, gas: I.Octets, cap: I.Octets) -> Maybe<&2, F.Facts>:
  do Maybe<&2, F.Facts>:
    fee : Word(256n) <- Int.Int.checked(256n, Int.Int.mul_ov(256n, False{}, S.units(gas), S.units(cap)))
    return F.Facts{net, signer, R.Transfer{}, net ++ suffix, [F.Payment{"0x" ++ D.hex_encode(to), S.units(amount)}], fee}

def native(+signer: String, +p: I.Plan) -> Type:
  I.Plan{_, _, _, t} = p
  I.Transfer{id, _, _, cap, gas, to, value} = t
  {S.native(signer, p) == expected(signer, "evm:" ++ Amount.decimal(id), ":native", to, value, gas, cap) : Maybe<&2, F.Facts>}

def token(+signer: String, +p: T.Payment) -> Type:
  T.Payment{net, _, _, cap, gas, contract, to, units} = p
  {S.token(signer, p) == expected(signer, "evm:" ++ Amount.decimal(I.chain(net)), ":erc20:" ++ D.hex_encode(contract), to, units, gas, cap) : Maybe<&2, F.Facts>}

def native_fields(+signer: String, +p: I.Plan) -> native(signer, p):
  I.Plan{_, _, _, t} = p
  I.Transfer{_, _, _, _, _, _, _} = t
  {==}

def token_fields(+signer: String, +p: T.Payment) -> token(signer, p):
  T.Payment{_, _, _, _, _, _, _, _} = p
  {==}

def fields(-A: Data, +r: I.Parse(A), -facts: A -> Type, extract: @+p:A -> facts(p)) -> P.OnDone(A, r, facts):
  match r:
    case Fail{_}:
      Unit{}
    case Done{+p}:
      extract(p)

law policy_matches_preimage:
  for +raw: I.Octets
  for +net: I.Network
  for +sig: I.Octets
  for +signer: String
  (L.accepted(raw, net, sig, D.hex_encode, I.prepare(raw, net)) &
   P.OnDone(T.Payment, T.prepare(raw, net), p => Sign.agreed(~D.hex_encode, raw, sig, p))) &
  P.OnDone(I.Plan, I.prepare(raw, net), p => native(signer, p)) &
  P.OnDone(T.Payment, T.prepare(raw, net), p => token(signer, p))
def policy_matches_preimage(raw, net, sig, signer):
  (Sign.signing_payloads(~D.hex_encode, raw, net, sig),
   (fields(I.Plan, I.prepare(raw, net), p => native(signer, p), +p => native_fields(signer, p)),
    fields(T.Payment, T.prepare(raw, net), p => token(signer, p), +p => token_fields(signer, p))))
