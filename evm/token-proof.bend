import Base
import ./token.bend as T
import ./intent.bend as I
import ./wire.bend as W
import ./LAWS.bend as L
import ./PROOF.bend as Native
import ../wallet/evm-auth-proof.bend as Auth
import ../amount.bend as Amount

def encoded(net: I.Network, nonce: I.Octets, tip: I.Octets, cap: I.Octets, gas: I.Octets, contract: I.Octets, recipient: I.Octets, units: I.Octets) -> I.Octets:
  args = List.append(&2, Nat, recipient, units)
  call : I.Octets = 169n <> 5n <> 156n <> 187n <> List.append(&2, Nat, List.replicate(Nat, 12n, 0n), args)
  suffix : I.Octets = 148n <> List.append(&2, Nat, contract, 128n <> 184n <> 68n <> List.append(&2, Nat, call, [192n]))
  List.append(&2, Nat, W.scalar(L.expected_chain(net)), List.append(&2, Nat, W.scalar(nonce), List.append(&2, Nat, W.scalar(tip), List.append(&2, Nat, W.scalar(cap), List.append(&2, Nat, W.scalar(gas), suffix)))))

def agreement(~hex: I.Octets -> String, +p: T.Payment, input: I.Octets, +sig: I.Octets) -> Type:
  T.Payment{+net, +nonce, +tip, +cap, +gas, +contract, +recipient, +units} = p
  +payload = encoded(net, nonce, tip, cap, gas, contract, recipient, units)
  {input == W.packet(payload) : I.Octets} & {T.signed(p, sig) == W.signed_packet(payload, sig) : I.Octets} &
  {T.lines(~hex, p) == ["Network: " ++ L.expected_name(net) ++ " chain ID: " ++ Amount.decimal(L.expected_chain(net)),
   "ERC-20 contract: 0x" ++ hex(contract), "Recipient: 0x" ++ hex(recipient), "Base units: " ++ Amount.decimal(units),
   "Nonce: " ++ Amount.decimal(nonce), "Gas limit: " ++ Amount.decimal(gas), "Max priority fee: " ++ Amount.decimal(tip) ++ " wei/gas",
   "Max fee: " ++ Amount.decimal(cap) ++ " wei/gas", "Contract behavior is not verified."] : List<&2, String>}

law review_matches_transfer:
  for ~hex: I.Octets -> String
  for +input: I.Octets
  for +p: T.Payment
  for +sig: I.Octets
  for +ok: {T.canonical(input, p) == True{} : Bool}
  agreement(~hex, p, input, sig)

def review_matches_transfer(hex, input, p, sig, ok):
  T.Payment{net, nonce, tip, cap, gas, contract, recipient, units} = p
  match net:
    case I.Ethereum{}:
      (Auth.exact(input, T.raw(p), ok), ({==}, {==}))
    case I.Sepolia{}:
      (Auth.exact(input, T.raw(p), ok), ({==}, {==}))
    case I.HyperEVM{}:
      (Auth.exact(input, T.raw(p), ok), ({==}, {==}))
    case I.HyperEVMMainnet{}:
      (Auth.exact(input, T.raw(p), ok), ({==}, {==}))
    case I.BaseMainnet{}:
      (Auth.exact(input, T.raw(p), ok), ({==}, {==}))
    case I.BaseSepolia{}:
      (Auth.exact(input, T.raw(p), ok), ({==}, {==}))

law canonical_transfer:
  for +p: T.Payment
  {T.canonical(T.raw(p), p) == True{} : Bool}

def canonical_transfer(p):
  Auth.refl(T.raw(p))
