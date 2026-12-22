import Base
import ../evm/intent.bend as Intent
import ../decoding.bend as Decode

def quantity(xs: Decode.Octets) -> String:
  +hex = Decode.hex_encode(xs)
  +significant = String.drop(hex, Bool.pick(Nat, String.starts_with(hex, "0"), 1n, 0n))
  "0x" ++ Bool.pick(String, String.eq(significant, ""), "0", significant)

def hyper(net: Intent.Network) -> Bool:
  match net:
    case Intent.HyperEVM{}: True{}
    case Intent.HyperEVMMainnet{}: True{}
    case Intent.Ethereum{}: False{}
    case Intent.Sepolia{}: False{}

type Tag is Data:
  Latest{}
  Pinned{hash: String}
  Pending{}

def select(latest: Bool, tip: Maybe<&2, String>) -> Tag:
  match latest tip:
    case True{} _: Latest{}
    case False{} Some{hash}: Pinned{hash}
    case False{} None{}: Pending{}

def state_tag(net: Intent.Network, tip: Maybe<&2, String>) -> Tag:
  select(hyper(net), tip)

def matches(net: Intent.Network, +pin: String, chain: String, named: String, canonical: String) -> Bool:
  String.eq(quantity(Intent.chain(net)), chain) && (String.eq(pin, named) && String.eq(pin, canonical))

def complete(height: Nat, +hash: String, +genesis: String) -> Bool:
  Nat.is_eq(height, 0n) && String.eq(hash, genesis)
