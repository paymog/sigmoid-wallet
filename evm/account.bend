import Base
import ../input.bend as Input
import ../keys.bend as Keys
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/address.bend as Addr
import ../derivation-key.bend as Key

def valid(path: List<&2, Bip.Step>) -> Bool:
  match path:
    case Con{Bip.Step{+purpose, True{}}, Con{Bip.Step{+coin, True{}}, Con{Bip.Step{+account, True{}}, Con{Bip.Step{+branch, False{}}, Con{Bip.Step{+index, False{}}, Nil{}}}}}}:
      Nat.is_eq(purpose, 44n) && Nat.is_eq(coin, 60n) && Nat.is_eq(branch, 0n)
    case _:
      False{}

def key(+path: String) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid derivation path")
    Input.check(valid(steps) && String.eq(path, Bip.path.show(steps)), "Use m/44'/60'/account'/0/index")
    seed : List<&2, Nat> <- Keys.seed()
    child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive.seed(Addr.Main{}, seed, steps))
    Input.require(List<&2, Nat>, Bip.secret(child), "Expected a private key")

def signer.ask(q: Key.Request) -> IO(List<&2, Nat>):
  match q:
    case Key.Uncompressed{k}:
      Keys.point(k)
    case Key.Keccak{m}:
      Keys.keccak(m)

def signer(secret: List<&2, Nat>) -> IO(Key.EvmSigner):
  Key.evm.signer(~IO, ~IO.pure, ~IO.bind, ~signer.ask, secret)
