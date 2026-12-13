import Base
import ./account.bend as Account
import ./intent.bend as Intent
import ./transaction.bend as Transaction
import ../hype/spot.bend as Spot
import ../source.bend as Source
import ../policy.bend as Policy
import ../derivation-key.bend as Key

def transfer(hype: Bool, json: Bool, mode: Policy.Mode, signer: String, key: List<&2, Nat>, text: String) -> IO(Unit):
  match hype json:
    case True{} True{}:
      Spot.sign(mode, signer, key, text)
    case True{} False{}:
      Transaction.sign(mode, signer, key, Intent.HyperEVM{}, text)
    case False{} _:
      Transaction.sign(mode, signer, key, Intent.Sepolia{}, text)

def print.signer(bound: Key.EvmSigner) -> IO(Unit):
  Key.EvmSigner{_, address} = bound
  IO.print(address)

def transfer.signer(hype: Bool, mode: Policy.Mode, bound: Key.EvmSigner, +text: String) -> IO(Unit):
  Key.EvmSigner{secret, address} = bound
  transfer(hype, String.starts_with(text, "{"), mode, address, secret, text)

def execute(action: Maybe<&2, Policy.Mode>, hype: Bool, key: List<&2, Nat>) -> IO(Unit):
  match action:
    case None{}:
      do IO<Unit>:
        bound : Key.EvmSigner <- Account.signer(key)
        print.signer(bound)
    case Some{mode}:
      do IO<Unit>:
        +text : String <- Source.stdin()
        bound : Key.EvmSigner <- Account.signer(key)
        transfer.signer(hype, mode, bound, text)

def run(action: Maybe<&2, Policy.Mode>, hype: Bool, path: String) -> IO(Unit):
  do IO<Unit>:
    k : List<&2, Nat> <- Account.key(path)
    execute(action, hype, k)
