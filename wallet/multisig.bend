import Base
import ./multi.bend as M
import ./build.bend as Build
import ./core.bend as Core
import ./descriptors.bend as Descriptors
import ./profile.bend as Profile
import ./public.bend as Public
import ./store.bend as Store
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/tx.bend as Tx
import ../btc/descriptor.bend as Descriptor
import ../input.bend as Input
import ../decoding.bend as Decode

def key(raw: Addr.Check, steps: List<&2, Bip.Step>, net: Addr.Network) -> IO(Public.Public):
  Addr.Check{+payload, check} = raw
  do IO<Public.Public>:
    first : M.Octets <- Public.digest(Tx.to_bytes(payload))
    second : M.Octets <- Public.digest(Tx.to_bytes(first))
    Input.check(Addr.same(List.take(&2, Nat, second, 4n), check) && M.cosigner_ok(Bip.ext.read(payload), steps, net), "Expected a BIP48 P2WSH account public key for this network")
    ext : Bip.Ext <- Input.require(Bip.Ext, Bip.ext.read(payload), "Invalid cosigner key")
    Public.account(ext)

def account(c: M.Cosigner, net: Addr.Network) -> IO(Public.Public):
  M.Cosigner{+fp, +path, xpub} = c
  do IO<Public.Public>:
    Input.bound_path(path)
    bytes : M.Octets <- Input.require(M.Octets, Decode.hex(fp), "Invalid fingerprint")
    Input.check(String.eq(fp, Decode.hex_encode(bytes)) && Nat.is_eq(String.length(fp), 8n), "Invalid fingerprint")
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid origin")
    Input.check(String.eq(path, Bip.path.show(steps)), "Invalid origin")
    raw : Addr.Check <- Input.require(Addr.Check, Addr.check.split(xpub), "Invalid cosigner key")
    key(raw, steps, net)

def accounts(cs: List<&2, M.Cosigner>, +net: Addr.Network) -> IO(List<&2, Public.Public>):
  match cs:
    case Nil{}:
      IO.pure(List<&2, Public.Public>, [])
    case Con{c, rest}:
      do IO<List<&2, Public.Public>>:
        head : Public.Public <- account(c, net)
        tail : List<&2, Public.Public> <- accounts(rest, net)
        return head <> tail

def pubs(keys: List<&2, Public.Public>) -> List<&2, M.Octets>:
  match keys:
    case Nil{}:
      []
    case Con{Public.Public{pub, _}, rest}:
      pub <> pubs(rest)

def children(keys: List<&2, Public.Public>, +branch: Nat, +index: Nat) -> IO(List<&2, Public.Public>):
  match keys:
    case Nil{}:
      IO.pure(List<&2, Public.Public>, [])
    case Con{root, rest}:
      do IO<List<&2, Public.Public>>:
        chain : Public.Public <- Public.child(root, branch)
        leaf : Public.Public <- Public.child(chain, index)
        tail : List<&2, Public.Public> <- children(rest, branch, index)
        return leaf <> tail

# The P2WSH address of the sorted multisig script at one branch and index.
def address(net: Addr.Network, k: Nat, keys: List<&2, Public.Public>, branch: Nat, index: Nat) -> IO(String):
  do IO<String>:
    leaves : List<&2, Public.Public> <- children(keys, branch, index)
    program : M.Octets <- Public.digest(Tx.to_bytes(M.script(k, pubs(leaves))))
    return Addr.segwit.encode(net, 0n, program)

def verify(indices: List<&2, Nat>, +node: Core.Node, +net: Addr.Network, +k: Nat, +keys: List<&2, Public.Public>, +desc: String, +branch: Nat) -> IO(Unit):
  match indices:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+index, rest}:
      do IO<Unit>:
        local : String <- address(net, k, keys, branch, index)
        remote : String <- Descriptors.derive(node, desc, index)
        Input.check(String.eq(local, remote), "Core derived a different multisig address")
        verify(rest, node, net, k, keys, desc, branch)

def first_path(cs: List<&2, M.Cosigner>) -> String:
  match cs:
    case Con{M.Cosigner{_, path, _}, _}:
      path
    case Nil{}:
      ""

def accept(p: M.Parsed, file: String, +name: String, +network: String, port: String, cookie: String, +net: Addr.Network, +receive: String, +change: String) -> IO(Unit):
  M.Parsed{+k, +cs} = p
  do IO<Unit>:
    Input.check(String.eq(receive, Descriptor.sum(M.body(k, cs, "0"))) && String.eq(change, Descriptor.sum(M.body(k, cs, "1"))), "Invalid descriptor pair or checksum")
    +roots : List<&2, Public.Public> <- accounts(cs, net)
    Input.check(M.policy(k, pubs(roots)), "Expected 2 to 15 distinct cosigner keys and a threshold from 1 to the key count")
    +node : Core.Node <- Core.connect(network, port, cookie)
    verify([0n, 1n, 2n], node, net, k, roots, receive, 0n)
    verify([0n, 1n, 2n], node, net, k, roots, change, 1n)
    first : String <- Descriptors.derive(node, receive, 0n)
    db : U32 <- Store.open(file)
    Descriptors.save(db, name, network, first, first_path(cs), receive, change)

def load(file: String, +name: String, +network: String, port: String, cookie: String, +receive: String, +change: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(receive), 2600n) && Nat.is_le(String.length(change), 2600n), "Descriptor too long")
    Input.check(Profile.name_ok(name) && Nat.is_lt(0n, String.length(name)) && Nat.is_le(String.length(name), 32n), "Invalid name")
    net : Addr.Network <- Build.network(network)
    parsed : M.Parsed <- Input.require(M.Parsed, M.parse(receive), "Expected wsh(sortedmulti(K,[ORIGIN]XPUB/0/*,...))")
    accept(parsed, file, name, network, port, cookie, net, receive, change)
