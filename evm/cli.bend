import Base
import ./account.bend as Account
import ./intent.bend as Intent
import ./transaction.bend as Transaction
import ../hype/spot.bend as Spot
import ../input.bend as Input
import ../policy.bend as Policy
import ../derivation-key.bend as Key
import ../keys.bend as Keys
import ../spend/attest.bend as Attest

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

def transfer(grant: Bool, token: Bool, hype: Bool, json: Bool, mainnet: Bool, mode: Policy.Mode, signer: String, key: Maybe<&2, List<&2, Nat>>, text: String, own: String) -> IO(Unit):
  match grant token hype json:
    case True{} _ _ _:
      Transaction.grant(mode, signer, key, network(hype, mainnet), text, own)
    case False{} True{} _ _:
      Transaction.token(mode, signer, key, network(hype, mainnet), text, own)
    case False{} False{} True{} True{}:
      Spot.sign(mainnet, mode, signer, key, text, own)
    case _ _ _ _:
      Transaction.sign(mode, signer, key, network(hype, mainnet), text, own)

def print.signer(bound: Key.EvmSigner) -> IO(Unit):
  Key.EvmSigner{_, address} = bound
  IO.print(address)

def transfer.signer(hype: Bool, mainnet: Bool, +mode: Policy.Mode, bound: Key.EvmSigner, +text: String, own: String) -> IO(Unit):
  Key.EvmSigner{secret, address} = bound
  transfer(String.starts_with(text, "approve:0x"), String.starts_with(text, "erc20:0x"), hype, String.starts_with(text, "{"), mainnet, mode, address, Keys.for_sign(List<&2, Nat>, mode, secret), text, own)

def prepare(hype: Bool, mainnet: Bool, mode: Policy.Mode, key: List<&2, Nat>, seed: List<&2, Nat>, text: String) -> IO(Unit):
  do IO<Unit>:
    bound : Key.EvmSigner <- Account.signer(key)
    own : String <- Attest.own(seed)
    transfer.signer(hype, mainnet, mode, bound, text, own)

def run(action: Maybe<&2, Policy.Mode>, hype: Bool, mainnet: Bool, path: String) -> IO(Unit):
  match action:
    case None{}:
      Account.key(path, key => _ => IO.bind(Key.EvmSigner, Unit, Account.signer(key), print.signer))
    case Some{mode}:
      do IO<Unit>:
        +text : String <- Input.stdin()
        Account.key(path, key => seed => prepare(hype, mainnet, mode, key, seed, text))
