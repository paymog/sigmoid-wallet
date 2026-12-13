import Base
import ../address.bend as Address
import ../bitcoin/address.bend as Bitcoin

def p2pkh.checked(ok: Bool, hash: Address.Octets) -> Maybe<&2, Address.Octets>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{Bitcoin.script(Bitcoin.P2PKH{hash})}

def p2pkh.script(+checksum: Address.Octets, decoded: Maybe<&2, Bitcoin.Check>) -> Maybe<&2, Address.Octets>:
  match decoded:
    case None{}:
      None{}
    case Some{Bitcoin.Check{hash, actual}}:
      p2pkh.checked(Bitcoin.same(checksum, actual), hash)

def p2pkh.decode(net: Bitcoin.Network, checksum: Address.Octets, text: String) -> Maybe<&2, Address.Octets>:
  p2pkh.script(checksum, Bitcoin.p2pkh.decode(net, text))

def witness.script(decoded: Maybe<&2, Bitcoin.Witness>) -> Maybe<&2, Address.Octets>:
  match decoded:
    case None{}:
      None{}
    case Some{Bitcoin.Witness{ver, program}}:
      Some{Bitcoin.segwit.script(ver, program)}

def witness.decode(net: Bitcoin.Network, text: String) -> Maybe<&2, Address.Octets>:
  witness.script(Bitcoin.segwit.decode(net, text))

def p2pkh(+net: Bitcoin.Network, +hash: Address.Octets, +checksum: Address.Octets) -> Maybe<&2, String>:
  +text = Bitcoin.p2pkh.encode(net, hash, checksum)
  Address.verified(Bitcoin.script(Bitcoin.P2PKH{hash}), text, p2pkh.decode(net, checksum, text))

def witness(+net: Bitcoin.Network, ver: Nat, +program: Address.Octets, dst: Bitcoin.Script) -> Maybe<&2, String>:
  +text = Bitcoin.segwit.encode(net, ver, program)
  Address.verified(Bitcoin.script(dst), text, witness.decode(net, text))

