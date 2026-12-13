import Base
import ../address.bend as Address
import ../address-proof.bend as Proof
import ../bitcoin/address.bend as Bitcoin
import ./address.bend as Checked

# The checksum supplied by the caller is the native hash256 prefix of version || hash.
def p2pkh(+net: Bitcoin.Network, +hash: Address.Octets, +checksum: Address.Octets) -> Proof.roundtrip.ok(Bitcoin.script(Bitcoin.P2PKH{hash}), Bitcoin.p2pkh.encode(net, hash, checksum), text => Checked.p2pkh.decode(net, checksum, text), Checked.p2pkh(net, hash, checksum)):
  +text = Bitcoin.p2pkh.encode(net, hash, checksum)
  Proof.roundtrip(Bitcoin.script(Bitcoin.P2PKH{hash}), text, s => Checked.p2pkh.decode(net, checksum, s), Checked.p2pkh.decode(net, checksum, text), {==})

def witness(+net: Bitcoin.Network, +ver: Nat, +program: Address.Octets, +dst: Bitcoin.Script) -> Proof.roundtrip.ok(Bitcoin.script(dst), Bitcoin.segwit.encode(net, ver, program), text => Checked.witness.decode(net, text), Checked.witness(net, ver, program, dst)):
  +text = Bitcoin.segwit.encode(net, ver, program)
  Proof.roundtrip(Bitcoin.script(dst), text, s => Checked.witness.decode(net, s), Checked.witness.decode(net, text), {==})

def p2wpkh(+net: Bitcoin.Network, +hash: Address.Octets) -> Proof.roundtrip.ok(Bitcoin.script(Bitcoin.P2WPKH{hash}), Bitcoin.segwit.encode(net, 0n, hash), text => Checked.witness.decode(net, text), Checked.witness(net, 0n, hash, Bitcoin.P2WPKH{hash})):
  witness(net, 0n, hash, Bitcoin.P2WPKH{hash})

def p2tr(+net: Bitcoin.Network, +key: Address.Octets) -> Proof.roundtrip.ok(Bitcoin.script(Bitcoin.P2TR{key}), Bitcoin.segwit.encode(net, 1n, key), text => Checked.witness.decode(net, text), Checked.witness(net, 1n, key, Bitcoin.P2TR{key})):
  witness(net, 1n, key, Bitcoin.P2TR{key})
