import Base
import ./wire.bend as Wire
import ./intent.bend as Intent
import ./review.bend as Review
import ./transfer-proof.bend as Transfer
import ./encode.bend as Encode
import ./parse-proof.bend as P

def size(+payload: Wire.Octets, +sig: Wire.Octets) -> Nat:
  Nat.add(List.length(&2, Nat, payload), List.length(&2, Nat, sig))

def header(short: Bool, n: Nat) -> Wire.Octets:
  match short:
    case True{}:
      [2n, 192n+n]
    case False{}:
      [2n, 248n, n]

def observe(+header_width: Nat, +unsigned_width: Nat, +raw: Wire.Octets) -> Wire.Octets & (Wire.Octets & Wire.Octets):
  +body = List.drop(&2, Nat, raw, header_width)
  (List.take(&2, Nat, raw, header_width), (List.take(&2, Nat, body, unsigned_width), List.drop(&2, Nat, body, unsigned_width)))

# On the one-byte RLP length domain, the signed envelope has the correct header and exactly the original field bytes followed by the signature.
law adds_signature:
  for +payload: Wire.Octets
  for +sig: Wire.Octets
  for -fits: {Nat.is_lt(size(payload, sig), 256n) == True{} : Bool}
  {observe(List.length(&2, Nat, header(Nat.is_lt(size(payload, sig), 56n), size(payload, sig))), List.length(&2, Nat, payload), Wire.signed_packet(payload, sig)) == (header(Nat.is_lt(size(payload, sig), 56n), size(payload, sig)), (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}

def expected_chain(network: Intent.Network) -> Wire.Octets:
  match network:
    case Intent.Ethereum{}:
      [1n]
    case Intent.Sepolia{}:
      [170n, 54n, 167n]
    case Intent.HyperEVM{}:
      [3n, 230n]
    case Intent.HyperEVMMainnet{}:
      [3n, 231n]
    case Intent.BaseMainnet{}: [33n, 5n]
    case Intent.BaseSepolia{}: [1n, 74n, 52n]

def expected_scope(network: Intent.Network) -> String:
  match network:
    case Intent.Ethereum{}:
      "ETH:1"
    case Intent.Sepolia{}:
      "ETH:11155111"
    case Intent.HyperEVM{}:
      "HYPE:998"
    case Intent.HyperEVMMainnet{}:
      "HYPE:999"
    case Intent.BaseMainnet{}: "BASE:8453"
    case Intent.BaseSepolia{}: "BASE:84532"

def expected_symbol(network: Intent.Network) -> String:
  match network:
    case Intent.Ethereum{}:
      "ETH"
    case Intent.Sepolia{}:
      "ETH"
    case Intent.HyperEVM{}:
      "HYPE"
    case Intent.HyperEVMMainnet{}:
      "HYPE"
    case Intent.BaseMainnet{}: "ETH"
    case Intent.BaseSepolia{}: "ETH"

def expected_name(network: Intent.Network) -> String:
  match network:
    case Intent.Ethereum{}:
      "Ethereum Mainnet"
    case Intent.Sepolia{}:
      "Ethereum Sepolia"
    case Intent.HyperEVM{}:
      "HyperEVM Testnet"
    case Intent.HyperEVMMainnet{}:
      "HyperEVM Mainnet"
    case Intent.BaseMainnet{}: "Base Mainnet"
    case Intent.BaseSepolia{}: "Base Sepolia"

def expected_lines(hex: Wire.Octets -> String, +network: Intent.Network, t: Intent.Transfer) -> List<&2, String>:
  Intent.Transfer{_, nonce, priority, maximum, gas, to, amount} = t
  ["Destination: 0x" ++ hex(to),
   "Network: " ++ expected_name(network) ++ " chain ID: " ++ Review.decimal(expected_chain(network)),
   "Amount (" ++ expected_symbol(network) ++ "): " ++ Review.decimal(amount) ++ " wei",
   "Nonce: " ++ Review.decimal(nonce),
   "Gas limit: " ++ Review.decimal(gas),
   "Max priority fee: " ++ Review.decimal(priority) ++ " wei/gas",
   "Max fee: " ++ Review.decimal(maximum) ++ " wei/gas",
   "Empty calldata can still execute code at the destination."]

def agreement(+raw: Wire.Octets, +network: Intent.Network, +signature: Wire.Octets, hex: Wire.Octets -> String, +plan: Intent.Plan) -> Type:
  Intent.Plan{_, _, _, +t} = plan
  +payload = Encode.fields(t)
  +n = size(payload, signature)
  +framing = header(Nat.is_lt(n, 56n), n)
  {Transfer.chain_id(t) == expected_chain(network) : Wire.Octets} &
  {Review.scope(plan) == expected_scope(network) : String} &
  {Review.lines(hex, plan) == expected_lines(hex, network, t) : List<&2, String>} &
  {Intent.preimage(plan) == raw : Wire.Octets} &
  {Wire.packet(payload) == raw : Wire.Octets} &
  {observe(List.length(&2, Nat, framing), List.length(&2, Nat, payload), Intent.signed(plan, signature)) == (framing, (payload, signature)) : Wire.Octets & (Wire.Octets & Wire.Octets)}

def accepted(+raw: Wire.Octets, +network: Intent.Network, +signature: Wire.Octets, hex: Wire.Octets -> String, result: Intent.Parse(Intent.Plan)) -> Type:
  P.OnDone(Intent.Plan, result, plan => agreement(raw, network, signature, hex, plan))

# For each accepted packet, the RLP fields in the signed prefix reconstruct the original hash input and supply the review in their protocol roles.
law review_matches_preimage:
  for +raw: Wire.Octets
  for +network: Intent.Network
  for +signature: Wire.Octets
  for -hex: Wire.Octets -> String
  accepted(raw, network, signature, hex, Intent.prepare(raw, network))
