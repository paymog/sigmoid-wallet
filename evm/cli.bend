import Base
import ./account.bend as Account
import ./transaction.bend as Transaction
import ../hype/spot.bend as Spot
import ../input.bend as Input

def transfer(hype: Bool, json: Bool, key: List<&2, Nat>, text: String) -> IO(Unit):
  match hype json:
    case True{} True{}:
      Spot.sign(key, text)
    case True{} False{}:
      Transaction.sign(key, 998n, "HYPE", text)
    case False{} _:
      Transaction.sign(key, 11155111n, "ETH", text)

def execute(sign: Bool, hype: Bool, +key: List<&2, Nat>) -> IO(Unit):
  match sign:
    case False{}:
      do IO<Unit>:
        address : String <- Account.address(key)
        IO.print(address)
    case True{}:
      do IO<Unit>:
        +text : String <- Input.stdin()
        address : String <- Account.address(key)
        IO.print_err("From: " ++ address)
        transfer(hype, String.starts_with(text, "{"), key, text)

def run(sign: Bool, hype: Bool, path: String) -> IO(Unit):
  do IO<Unit>:
    k : List<&2, Nat> <- Account.key(path)
    execute(sign, hype, k)
