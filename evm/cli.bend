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

type Pins is Data:
  NoPins{}
  Vault{vault: Intent.Octets, asset: Intent.Octets}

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

def dispatch(pins: Pins, net: Intent.Network, mode: Policy.Mode, address: String, key: Maybe<&2, Intent.Octets>, +text: String, own: String) -> IO(Unit):
  match pins:
    case Vault{v, a}: Transaction.vault(mode, address, key, net, text, own, v, a)
    case NoPins{}: transfer(String.starts_with(text, "swap:0x"), String.starts_with(text, "approve:0x"), String.starts_with(text, "erc20:0x"), String.starts_with(text, "{"), net, mode, address, key, text, own)

def transfer.signer(pins: Pins, net: Intent.Network, +mode: Policy.Mode, bound: Key.EvmSigner, +text: String, own: String) -> IO(Unit):
  Key.EvmSigner{secret, address} = bound
  dispatch(pins, net, mode, address, Keys.for_sign(List<&2, Nat>, mode, secret), text, own)

def prepare(pins: Pins, net: Intent.Network, mode: Policy.Mode, key: List<&2, Nat>, seed: List<&2, Nat>, text: String) -> IO(Unit):
  do IO<Unit>:
    bound : Key.EvmSigner <- Account.signer(key)
    own : String <- Attest.own(seed)
    transfer.signer(pins, net, mode, bound, text, own)

def check(pins: Pins, text: String) -> IO(Unit):
  match pins:
    case NoPins{}: Input.check(Bool.not(String.starts_with(text, "vault:")), "Vault requests require --vault ADDRESS --asset ADDRESS")
    case Vault{_, _}: Input.check(String.starts_with(text, "vault:0x"), "--vault and --asset require a vault:0x request")

def run(+pins: Pins, action: Maybe<&2, Policy.Mode>, net: Intent.Network, path: String) -> IO(Unit):
  match action:
    case None{}:
      Account.key(path, key => _ => IO.bind(Key.EvmSigner, Unit, Account.signer(key), print.signer))
    case Some{mode}:
      do IO<Unit>:
        +text : String <- Input.stdin()
        check(pins, text)
        Account.key(path, key => seed => prepare(pins, net, mode, key, seed, text))
