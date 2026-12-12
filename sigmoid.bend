import Base
import ./btc/cli.bend as Bitcoin
import ./input.bend as Input
import ./evm/cli.bend as Evm
import ./sol/cli.bend as Sol

type Chain is Data:
  Eth{}
  Hype{}
  Solana{}

def network(chain: Chain) -> String:
  match chain:
    case Eth{}:
      "sepolia"
    case Hype{}:
      "testnet"
    case Solana{}:
      "devnet"

def default_path(chain: Chain) -> String:
  match chain:
    case Solana{}:
      "m/44'/501'/0'/0'"
    case _:
      "m/44'/60'/0'/0/0"

def execute(chain: Chain, sign: Bool, path: String) -> IO(Unit):
  match chain:
    case Eth{}:
      Evm.run(sign, False{}, path)
    case Hype{}:
      Evm.run(sign, True{}, path)
    case Solana{}:
      Sol.run(sign, path)

def account(+chain: Chain, +cmd: String, flag: String, net: String, +path: String) -> IO(Unit):
  +sign = String.eq(cmd, "sign")
  do IO<Unit>:
    Input.check(sign || String.eq(cmd, "address"), "Expected address or sign")
    Input.check(String.eq(flag, "--network") && String.eq(net, network(chain)), "Expected --network " ++ network(chain))
    Input.bound_path(path)
    execute(chain, sign, path)

def run(+chain: Chain, args: List<String>) -> IO(Unit):
  match args:
    case Con{cmd, Nil{}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "--help"), "Specify --network " ++ network(chain))
        IO.print("address|sign --network " ++ network(chain) ++ " [--path PATH]\nDefault path: " ++ default_path(chain) ++ "\nUse disposable test keys only. Signing reads stdin without confirmation.")
    case Con{cmd, Con{flag, Con{net, Nil{}}}}:
      account(chain, cmd, flag, net, default_path(chain))
    case Con{cmd, Con{flag, Con{net, Con{opt, Con{path, Nil{}}}}}}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--path"), "Expected --path")
        account(chain, cmd, flag, net, path)
    case _:
      IO.die(Unit, 2, "Expected address|sign --network " ++ network(chain) ++ " [--path PATH]")

def route(btc: Bool, eth: Bool, sol: Bool, hype: Bool, help: Bool, args: List<String>) -> IO(Unit):
  match btc eth sol hype help:
    case True{} _ _ _ _:
      Bitcoin.run(args)
    case _ True{} _ _ _:
      run(Eth{}, args)
    case _ _ True{} _ _:
      run(Solana{}, args)
    case _ _ _ True{} _:
      run(Hype{}, args)
    case _ _ _ _ True{}:
      IO.print("Usage: sigmoid <btc|eth|sol|hype> <command> [options]\nRun sigmoid <chain> --help for usage.")
    case _ _ _ _ _:
      IO.die(Unit, 2, "Unknown chain. Run sigmoid --help.")

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+chain, rest}}:
      route(String.eq(chain, "btc"), String.eq(chain, "eth"), String.eq(chain, "sol"), String.eq(chain, "hype"), String.eq(chain, "--help"), rest)
    case _:
      IO.die(Unit, 2, "Specify a chain. Run sigmoid --help.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
