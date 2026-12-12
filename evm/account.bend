import Base
import ../input.bend as Input
import ../keys.bend as Keys
import bend-kit-bitcoin@0.1.8.0/bip32.bend as Bip
import bend-kit-bitcoin@0.1.8.0/bitcoin.bend as Btc
import bend-kit-bitcoin@0.1.8.0/address.bend as Addr
import bend-kit-bitcoin@0.1.8.0/tx.bend as Tx

def valid(path: List<&2, Bip.Step>) -> Bool:
  match path:
    case Con{Bip.Step{+purpose, True{}}, Con{Bip.Step{+coin, True{}}, Con{Bip.Step{+account, True{}}, Con{Bip.Step{+branch, False{}}, Con{Bip.Step{+index, False{}}, Nil{}}}}}}:
      Nat.is_eq(purpose, 44n) && Nat.is_eq(coin, 60n) && Nat.is_eq(branch, 0n)
    case _:
      False{}

def private(e: Bip.Ext) -> IO(List<&2, Nat>):
  match e:
    case Bip.Ext{_, _, _, _, _, Bip.Private{k}}:
      IO.pure(List<&2, Nat>, k)
    case _:
      IO.die(List<&2, Nat>, 1, "Expected a private key")

def key(+path: String) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid derivation path")
    Input.check(valid(steps) && String.eq(path, Bip.path.show(steps)), "Use m/44'/60'/account'/0/index")
    seed : List<&2, Nat> <- Keys.seed()
    root : Bip.Ext <- IO.try(Bip.Ext, Btc.master(Addr.Main{}, seed))
    child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(steps, root))
    private(child)

def checksum(s: String, hash: String) -> String:
  match s hash:
    case SCon{+c, rest} SCon{Chr{+digit}, more}:
      SCon{Bool.pick(Char, U32.is_ge(digit, 56), Char.to_upper(c), c), checksum(rest, more)}
    case _ _:
      SNil{}

def address(k: List<&2, Nat>) -> IO(String):
  do IO<String>:
    point : List<&2, Nat> <- Keys.point(k)
    digest : List<&2, Nat> <- Keys.keccak(List.drop(&2, Nat, point, 1n))
    +lower : String = Keys.hex(List.drop(&2, Nat, digest, 12n))
    hash : List<&2, Nat> <- Keys.keccak(Tx.octets(lower))
    return "0x" ++ checksum(lower, Keys.hex(hash))
