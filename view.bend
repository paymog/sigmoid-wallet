import Base
import ./wallet/results.bend as Results
import ./wallet/result.bend as R

def help() -> String:
  "{\"usage\":\"sigmoid-view --db FILE COMMAND [NAME [ID]] " ++
  "(Bitcoin receive addresses: addresses NAME)\",\"commands\":[" ++
  "\"list\",\"addresses\",\"plan\",\"plans\",\"payments\",\"outcome\",\"preview\",\"review\",\"reconcile\"," ++
  "\"balance\",\"history\",\"utxos\",\"status\"," ++
  "\"evm-show\",\"evm-token-show\",\"evm-allowances\",\"sol-nonce-show\",\"sol-show\",\"sol-token-show\",\"hyper-show\",\"tokens\"]}"

def run(args: List<String>) -> IO(Unit):
  match args:
    case [_, "--help"]:
      IO.print(R.encode(R.Success{"help", help()}))
    case Con{_, rest}:
      Results.run(rest)
    case _:
      Results.run([])

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
