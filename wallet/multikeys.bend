import Base
import ./multi.bend as M
import ./psbt.bend as B
import ./public.bend as Public
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../input.bend as Input
import ../decoding.bend as Decode

type Account is Data:
  Account{root: Public.Public, origin: M.Octets}

def root(raw: Addr.Check, +steps: List<&2, Bip.Step>, net: Addr.Network, +fp: M.Octets) -> IO(Account):
  Addr.Check{+payload, check} = raw
  do IO<Account>:
    first : M.Octets <- Public.digest(Tx.to_bytes(payload))
    second : M.Octets <- Public.digest(Tx.to_bytes(first))
    Input.check(Addr.same(List.take(&2, Nat, second, 4n), check) && M.cosigner_ok(Bip.ext.read(payload), steps, net), "Expected a BIP48 P2WSH account public key for this network")
    ext : Bip.Ext <- Input.require(Bip.Ext, Bip.ext.read(payload), "Invalid cosigner key")
    key : Public.Public <- Public.account(ext)
    return Account{key, Tx.cat(fp, Public.steps(steps))}

# The checked account key of one cosigner and the octets of its key origin.
def account(c: M.Cosigner, net: Addr.Network) -> IO(Account):
  M.Cosigner{+fp, +path, xpub} = c
  do IO<Account>:
    Input.bound_path(path)
    +bytes : M.Octets <- Input.require(M.Octets, Decode.hex(fp), "Invalid fingerprint")
    Input.check(String.eq(fp, Decode.hex_encode(bytes)) && Nat.is_eq(String.length(fp), 8n), "Invalid fingerprint")
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid origin")
    Input.check(String.eq(path, Bip.path.show(steps)), "Invalid origin")
    raw : Addr.Check <- Input.require(Addr.Check, Addr.check.split(xpub), "Invalid cosigner key")
    root(raw, steps, net, bytes)

def accounts(cs: List<&2, M.Cosigner>, +net: Addr.Network) -> IO(List<&2, Account>):
  match cs:
    case Nil{}:
      IO.pure(List<&2, Account>, [])
    case Con{c, rest}:
      do IO<List<&2, Account>>:
        head : Account <- account(c, net)
        tail : List<&2, Account> <- accounts(rest, net)
        return head <> tail

def pubs(keys: List<&2, Account>) -> List<&2, M.Octets>:
  match keys:
    case Nil{}:
      []
    case Con{Account{Public.Public{pub, _}, _}, rest}:
      pub <> pubs(rest)

def pub(key: Public.Public) -> M.Octets:
  Public.Public{bytes, _} = key
  bytes

# Each cosigner key at one branch and index, with its full key origin.
def children(keys: List<&2, Account>, +branch: Nat, +index: Nat) -> IO(List<&2, P.Entry>):
  match keys:
    case Nil{}:
      IO.pure(List<&2, P.Entry>, [])
    case Con{Account{root, origin}, rest}:
      do IO<List<&2, P.Entry>>:
        chain : Public.Public <- Public.child(root, branch)
        leaf : Public.Public <- Public.child(chain, index)
        tail : List<&2, P.Entry> <- children(rest, branch, index)
        return P.Entry{pub(leaf), Tx.cat(origin, Tx.cat(Tx.le(4n, branch), Tx.le(4n, index)))} <> tail

def keys(entries: List<&2, P.Entry>) -> List<&2, M.Octets>:
  match entries:
    case Nil{}:
      []
    case Con{P.Entry{key, _}, rest}:
      key <> keys(rest)

def bound(entries: List<&2, P.Entry>, script: M.Octets, witness: M.Octets) -> IO(B.Key):
  match entries:
    case Con{P.Entry{pub, origin}, rest}:
      IO.pure(B.Key, B.OriginKey{False{}, pub, origin, script, witness, rest})
    case Nil{}:
      IO.die(B.Key, 1, "Missing cosigner key")

# The P2WSH key of the sorted multisig script at one branch and index.
def key(+k: Nat, accounts: List<&2, Account>, +branch: Nat, +index: Nat) -> IO(B.Key):
  do IO<B.Key>:
    Input.check(Nat.is_le(branch, 1n) && Nat.is_lt(index, 2147483648n), "Invalid public derivation")
    +entries : List<&2, P.Entry> <- children(accounts, branch, index)
    +witness : M.Octets = M.script(k, keys(entries))
    program : M.Octets <- Public.digest(Tx.to_bytes(witness))
    bound(entries, Addr.segwit.script(0n, program), witness)

def address(net: Addr.Network, key: B.Key) -> String:
  match key:
    case B.OriginKey{_, _, _, script, _, _}:
      Addr.segwit.encode(net, 0n, List.drop(&2, Nat, script, 2n))
