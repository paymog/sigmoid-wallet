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
    case Intent.BaseMainnet{}: False{}
    case Intent.BaseSepolia{}: False{}

# Local Ethereum nodes use a trusted genesis. HyperEVM uses a trusted canonical anchor.
def anchor(net: Intent.Network, pin: String) -> String:
  match net:
    case Intent.BaseMainnet{}: "0xf712aa9241cc24369b143cf6dce85f0902a9731e70d66818a3a5845b296c73dd"
    case Intent.BaseSepolia{}: "0x0dcc9e089e30b90ddfc55be9a37dd15bc551aeee999d2e2b51414c54eaf934e4"
    case Intent.Ethereum{}: pin
    case Intent.Sepolia{}: pin
    case Intent.HyperEVM{}: pin
    case Intent.HyperEVMMainnet{}: pin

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

def matches(+net: Intent.Network, +pin: String, chain: String, named: String, canonical: String) -> Bool:
  String.eq(quantity(Intent.chain(net)), chain) && (String.eq(anchor(net, pin), pin) && (String.eq(pin, named) && String.eq(pin, canonical)))

def complete(height: Nat, +hash: String, +genesis: String) -> Bool:
  Nat.is_eq(height, 0n) && String.eq(hash, genesis)
