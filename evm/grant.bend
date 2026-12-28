import Base
import ./intent.bend as I
import ./token.bend as T
import ./wire.bend as W
import ./policy.bend as S
import ../amount.bend as Amount
import ../decoding.bend as D
import ../spend/facts.bend as F
import ../spend/rules.bend as R

def calldata(spender: I.Octets, units: I.Octets) -> I.Octets:
  9n <> 94n <> 167n <> 179n <> List.append(&2, Nat, List.replicate(Nat, 12n, 0n), List.append(&2, Nat, spender, units))

def raw(p: T.Payment) -> I.Octets:
  W.packet(T.encode(~calldata, p))

def signed(p: T.Payment, sig: I.Octets) -> I.Octets:
  W.signed_packet(T.encode(~calldata, p), sig)

def admit(input: I.Octets, +p: T.Payment) -> I.Parse(T.Payment):
  T.Payment{_, _, _, _, _, _, spender, units} = p
  do Result<&2, &2, String, T.Payment>:
    _ : Unit <- I.check(I.equal_bytes(input, raw(p)), "Expected canonical ERC-20 approval with zero native value")
    _ : Unit <- I.check(Bool.not(I.equal_bytes(spender, List.replicate(Nat, 20n, 0n))), "Zero spender")
    _ : Unit <- I.check(Bool.not(I.equal_bytes(units, List.replicate(Nat, 32n, 255n))), "Unlimited approval")
    return p

def prepare(+input: I.Octets, net: I.Network) -> I.Parse(T.Payment):
  do Result<&2, &2, String, T.Payment>:
    payload : I.Octets <- I.body(input)
    T.body(~admit, input, net, payload)

def lines(revoke: Bool, p: T.Payment) -> List<&2, String>:
  T.Payment{+net, nonce, tip, cap, gas, contract, spender, units} = p
  [Bool.pick(String, revoke, "Revoke ERC-20 allowance", "Grant ERC-20 allowance"),
   "Network: " ++ I.name(net) ++ " chain ID: " ++ Amount.decimal(I.chain(net)),
   "ERC-20 contract: 0x" ++ D.hex_encode(contract), "Spender: 0x" ++ D.hex_encode(spender),
   "Base units: " ++ Amount.decimal(units), "Nonce: " ++ Amount.decimal(nonce),
   "Gas limit: " ++ Amount.decimal(gas), "Max priority fee: " ++ Amount.decimal(tip) ++ " wei/gas",
   "Max fee: " ++ Amount.decimal(cap) ++ " wei/gas", "Contract behavior is not verified."]

def scope(net: I.Network) -> String:
  I.scope(net) ++ ":approve"

def finish(cost: Maybe<&2, Word(256n)>, signer: String, +p: T.Payment) -> I.Parse(S.Accepted<T.Payment>):
  match cost:
    case None{}: Fail{"EVM maximum fee exceeds 256 bits"}
    case Some{fee}:
      T.Payment{+net, _, _, _, _, contract, spender, +units} = p
      +revoke = I.equal_bytes(units, List.replicate(Nat, 32n, 0n))
      +id = I.spending(net)
      payments = Bool.pick(List<&2, F.Payment>, revoke, [], [F.Payment{"0x" ++ D.hex_encode(spender), S.units(units)}])
      facts : F.Facts = F.Facts{id, signer, R.Transfer{}, id ++ ":erc20:" ++ D.hex_encode(contract), payments, fee}
      Done{S.Accepted{p, scope(net), lines(revoke, p), raw(p), facts}}

def review(signer: String, +p: T.Payment) -> I.Parse(S.Accepted<T.Payment>):
  T.Payment{_, _, _, cap, gas, _, _, _} = p
  finish(S.cost(gas, cap), signer, p)

def decide(input: I.Octets, net: I.Network, signer: String) -> I.Parse(S.Accepted<T.Payment>):
  Result.bind(&2, &2, String, T.Payment, S.Accepted<T.Payment>, prepare(input, net), p => review(signer, p))
