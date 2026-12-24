import Base
import ./wallet/results.bend as Results
import ./wallet/result.bend as R

def run(args: List<String>) -> IO(Unit):
  match args:
    case [_, "--help"]:
      IO.print(R.encode(R.Success{"help", "{\"usage\":\"sigmoid-view --db FILE COMMAND [NAME [ID]]\",\"commands\":[" ++
        "\"list\",\"plan\",\"preview\",\"balance\",\"history\",\"utxos\",\"status\",\"evm-show\",\"evm-token-show\",\"sol-show\",\"sol-token-show\",\"hyper-show\",\"tokens\"]}"}))
    case Con{_, rest}:
      Results.run(rest)
    case _:
      Results.run([])

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
