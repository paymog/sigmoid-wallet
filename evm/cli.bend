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

def transfer(swap: Bool, grant: Bool, token: Bool, json: Bool, +net: Intent.Network, mode: Policy.Mode, signer: String, key: Maybe<&2, List<&2, Nat>>, text: String, own: String) -> IO(Unit):
  match swap grant token json net:
    case True{} _ _ _ _:
      Transaction.swap(mode, signer, key, net, text, own)
    case False{} True{} _ _ _:
      Transaction.grant(mode, signer, key, net, text, own)
    case False{} False{} True{} _ _:
      Transaction.token(mode, signer, key, net, text, own)
    case False{} False{} False{} True{} Intent.HyperEVM{}:
      Spot.sign(False{}, mode, signer, key, text, own)
    case False{} False{} False{} True{} Intent.HyperEVMMainnet{}:
      Spot.sign(True{}, mode, signer, key, text, own)
    case _ _ _ _ _:
      Transaction.sign(mode, signer, key, net, text, own)

def print.signer(bound: Key.EvmSigner) -> IO(Unit):
  Key.EvmSigner{_, address} = bound
  IO.print(address)

def transfer.signer(net: Intent.Network, +mode: Policy.Mode, bound: Key.EvmSigner, +text: String, own: String) -> IO(Unit):
  Key.EvmSigner{secret, address} = bound
  transfer(String.starts_with(text, "swap:0x"), String.starts_with(text, "approve:0x"), String.starts_with(text, "erc20:0x"), String.starts_with(text, "{"), net, mode, address, Keys.for_sign(List<&2, Nat>, mode, secret), text, own)

def prepare(net: Intent.Network, mode: Policy.Mode, key: List<&2, Nat>, seed: List<&2, Nat>, text: String) -> IO(Unit):
  do IO<Unit>:
    bound : Key.EvmSigner <- Account.signer(key)
    own : String <- Attest.own(seed)
    transfer.signer(net, mode, bound, text, own)

def run(action: Maybe<&2, Policy.Mode>, net: Intent.Network, path: String) -> IO(Unit):
  match action:
    case None{}:
      Account.key(path, key => _ => IO.bind(Key.EvmSigner, Unit, Account.signer(key), print.signer))
    case Some{mode}:
      do IO<Unit>:
        +text : String <- Input.stdin()
        Account.key(path, key => seed => prepare(net, mode, key, seed, text))
