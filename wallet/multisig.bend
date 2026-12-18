import Base
import ./multi.bend as M
import ./multikeys.bend as MK
import ./build.bend as Build
import ./core.bend as Core
import ./descriptors.bend as Descriptors
import ./profile.bend as Profile
import ./psbt.bend as B
import ./store.bend as Store
import ../bitcoin/address.bend as Addr
import ../btc/descriptor.bend as Descriptor
import ../input.bend as Input

def verify(indices: List<&2, Nat>, +node: Core.Node, +net: Addr.Network, +k: Nat, +keys: List<&2, MK.Account>, +desc: String, +branch: Nat) -> IO(Unit):
  match indices:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+index, rest}:
      do IO<Unit>:
        key : B.Key <- MK.key(k, keys, branch, index)
        remote : String <- Descriptors.derive(node, desc, index)
        Input.check(String.eq(MK.address(net, key), remote), "Core derived a different multisig address")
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
    +roots : List<&2, MK.Account> <- MK.accounts(cs, net)
    Input.check(M.policy(k, MK.pubs(roots)), "Expected 2 to 15 distinct cosigner keys and a threshold from 1 to the key count")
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
