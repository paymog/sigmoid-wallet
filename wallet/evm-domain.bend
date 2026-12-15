import Base
import ../evm/intent.bend as Intent
import ../decoding.bend as Decode

def quantity(xs: Decode.Octets) -> String:
  +hex = Decode.hex_encode(xs)
  +significant = String.drop(hex, Bool.pick(Nat, String.starts_with(hex, "0"), 1n, 0n))
  "0x" ++ Bool.pick(String, String.eq(significant, ""), "0", significant)

def matches(net: Intent.Network, genesis: String, chain: String, root: String) -> Bool:
  String.eq(quantity(Intent.chain(net)), chain) && String.eq(genesis, root)

def complete(height: Nat, +hash: String, +genesis: String) -> Bool:
  Nat.is_eq(height, 0n) && String.eq(hash, genesis)
