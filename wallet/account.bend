import Base
import ../bitcoin/address.bend as Bitcoin
import ../decoding.bend as Decode
import ../sol/address.bend as Sol

type Account is Data:
  Account{chain: String, network: String, address: String, kind: String, payload: Decode.Octets}

def witness(net: Bitcoin.Network, network: String, decoded: Maybe<&2, Bitcoin.Witness>) -> Maybe<&2, Account>:
  match decoded:
    case Some{Bitcoin.Witness{+v, +program}}:
      +size = List.length(&2, Nat, program)
      +wpkh = Nat.is_eq(v, 0n) && Nat.is_eq(size, 20n)
      tap = Nat.is_eq(v, 1n) && Nat.is_eq(size, 32n)
      kind = Bool.pick(String, wpkh, "P2WPKH", "P2TR")
      address = Bitcoin.segwit.encode(net, v, program)
      Bool.pick(Maybe<&2, Account>, wpkh || tap, Some{Account{"btc", network, address, kind, Bitcoin.segwit.script(v, program)}}, None{})
    case None{}:
      None{}

def bitcoin(+net: Bitcoin.Network, network: String, address: String) -> Maybe<&2, Account>:
  witness(net, network, Bitcoin.segwit.decode(net, address))

def wsh(decoded: Maybe<&2, Bitcoin.Witness>) -> Bool:
  match decoded:
    case Some{Bitcoin.Witness{v, program}}:
      Nat.is_eq(v, 0n) && Nat.is_eq(List.length(&2, Nat, program), 32n)
    case None{}:
      False{}

# A P2WSH address on the network. Payments to script hashes stay unsupported.
def script_hash(network: String, +address: String) -> Bool:
  match network:
    case "mainnet":
      wsh(Bitcoin.segwit.decode(Bitcoin.Main{}, address))
    case "signet":
      wsh(Bitcoin.segwit.decode(Bitcoin.Signet{}, address))
    case "regtest":
      wsh(Bitcoin.segwit.decode(Bitcoin.Regtest{}, address))
    case _:
      False{}

def solana(network: String, +address: String, decoded: Maybe<&2, Decode.Octets>) -> Maybe<&2, Account>:
  match decoded:
    case Some{+key}:
      ok = Nat.is_eq(List.length(&2, Nat, key), 32n) && String.eq(address, Sol.encode(key))
      Bool.pick(Maybe<&2, Account>, ok, Some{Account{"sol", network, address, "public-key", key}}, None{})
    case None{}:
      None{}

def evm(chain: String, network: String, address: String, decoded: Maybe<&2, Decode.Octets>) -> Maybe<&2, Account>:
  match decoded:
    case Some{+key}:
      Bool.pick(Maybe<&2, Account>, Nat.is_eq(List.length(&2, Nat, key), 20n), Some{Account{chain, network, address, "EVM", key}}, None{})
    case None{}:
      None{}

def inspect.bounded(ok: Bool, +chain: String, +network: String, +address: String) -> Maybe<&2, Account>:
  match ok:
    case False{}:
      None{}
    case True{}:
      match chain network:
        case "btc" "mainnet":
          bitcoin(Bitcoin.Main{}, "mainnet", address)
        case "btc" "signet":
          bitcoin(Bitcoin.Signet{}, "signet", address)
        case "btc" "regtest":
          bitcoin(Bitcoin.Regtest{}, "regtest", address)
        case "sol" "devnet":
          solana("devnet", address, Sol.decode(address))
        case "sol" "mainnet":
          solana("mainnet", address, Sol.decode(address))
        case "eth" "mainnet":
          evm("eth", "mainnet", address, Decode.hex(String.drop(address, 2n)))
        case "eth" "sepolia":
          evm("eth", "sepolia", address, Decode.hex(String.drop(address, 2n)))
        case "hype" "mainnet":
          evm("hype", "mainnet", address, Decode.hex(String.drop(address, 2n)))
        case "hype" "testnet":
          evm("hype", "testnet", address, Decode.hex(String.drop(address, 2n)))
        case _ _:
          None{}

def inspect(+chain: String, network: String, +address: String) -> Maybe<&2, Account>:
  evm_chain = String.eq(chain, "eth") || String.eq(chain, "hype")
  ok = Nat.is_le(String.length(address), 90n) && (Bool.not(evm_chain) || String.starts_with(address, "0x"))
  inspect.bounded(ok, chain, network, address)
