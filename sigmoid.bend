import Base
import ./btc/cli.bend as Bitcoin

def route(btc: Bool, help: Bool, args: List<String>) -> IO(Unit):
  match btc help:
    case True{} _:
      Bitcoin.run(args)
    case False{} True{}:
      IO.print("Usage: sigmoid <chain> <command> [options]\nAvailable chains: btc. Run sigmoid btc --help.")
    case False{} False{}:
      IO.die(Unit, 2, "Unknown chain. Run sigmoid --help.")

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+chain, rest}}:
      route(String.eq(chain, "btc"), String.eq(chain, "--help"), rest)
    case _:
      IO.die(Unit, 2, "Specify a chain. Run sigmoid --help.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
