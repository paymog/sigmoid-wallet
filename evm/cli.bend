import Base
import ./account.bend as Account
import ./intent.bend as Intent
import ./transaction.bend as Transaction
import ../hype/spot.bend as Spot
import ../source.bend as Source
import ../policy.bend as Policy
import ../derivation-key.bend as Key

def network(hype: Bool, mainnet: Bool) -> Intent.Network:
  match hype mainnet:
    case False{} True{}:
      Intent.Ethereum{}
    case False{} False{}:
      Intent.Sepolia{}
    case True{} True{}:
      Intent.HyperEVMMainnet{}
    case True{} False{}:
      Intent.HyperEVM{}

def transfer(hype: Bool, json: Bool, mainnet: Bool, mode: Policy.Mode, signer: String, key: List<&2, Nat>, text: String) -> IO(Unit):
  match hype json:
    case True{} True{}:
      Spot.sign(mainnet, mode, signer, key, text)
    case _ _:
      Transaction.sign(mode, signer, key, network(hype, mainnet), text)

def print.signer(bound: Key.EvmSigner) -> IO(Unit):
  Key.EvmSigner{_, address} = bound
  IO.print(address)

def transfer.signer(hype: Bool, mainnet: Bool, mode: Policy.Mode, bound: Key.EvmSigner, +text: String) -> IO(Unit):
  Key.EvmSigner{secret, address} = bound
  transfer(hype, String.starts_with(text, "{"), mainnet, mode, address, secret, text)

def execute(action: Maybe<&2, Policy.Mode>, hype: Bool, mainnet: Bool, key: List<&2, Nat>) -> IO(Unit):
  match action:
    case None{}:
      do IO<Unit>:
        bound : Key.EvmSigner <- Account.signer(key)
        print.signer(bound)
    case Some{mode}:
      do IO<Unit>:
        +text : String <- Source.stdin()
        bound : Key.EvmSigner <- Account.signer(key)
        transfer.signer(hype, mainnet, mode, bound, text)

def run(action: Maybe<&2, Policy.Mode>, hype: Bool, mainnet: Bool, path: String) -> IO(Unit):
  do IO<Unit>:
    k : List<&2, Nat> <- Account.key(path)
    execute(action, hype, mainnet, k)
