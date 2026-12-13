import Base
import ./btc/cli.bend as Bitcoin
import ./input.bend as Input
import ./evm/cli.bend as Evm
import ./sol/cli.bend as Sol
import ./policy.bend as Policy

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

def execute(chain: Chain, action: Maybe<&2, Policy.Mode>, path: String) -> IO(Unit):
  match chain:
    case Eth{}:
      Evm.run(action, False{}, path)
    case Hype{}:
      Evm.run(action, True{}, path)
    case Solana{}:
      Sol.run(action, path)

def account(+chain: Chain, +cmd: String, flag: String, net: String, +path: String) -> IO(Unit):
  +review = String.eq(cmd, "review")
  do IO<Unit>:
    Input.check(review || String.eq(cmd, "address"), "Expected address or review. To sign, add --approve CODE from review.")
    Input.check(String.eq(flag, "--network") && String.eq(net, network(chain)), "Expected --network " ++ network(chain))
    Input.bound_path(path)
    execute(chain, Bool.pick(Maybe<&2, Policy.Mode>, review, Some{Policy.Review{}}, None{}), path)

def approve(+chain: Chain, cmd: String, flag: String, net: String, +path: String, opt: String, code: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(cmd, "sign") && String.eq(opt, "--approve"), "Expected sign with --approve CODE")
    Input.check(String.eq(flag, "--network") && String.eq(net, network(chain)), "Expected --network " ++ network(chain))
    Input.bound_path(path)
    execute(chain, Some{Policy.Sign{code}}, path)

def option(approval: Bool, +chain: Chain, cmd: String, flag: String, net: String, opt: String, value: String) -> IO(Unit):
  match approval:
    case True{}:
      approve(chain, cmd, flag, net, default_path(chain), opt, value)
    case False{}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--path"), "Expected --path or --approve")
        account(chain, cmd, flag, net, value)

def run(+chain: Chain, args: List<String>) -> IO(Unit):
  match args:
    case Con{cmd, Nil{}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "--help"), "Specify --network " ++ network(chain))
        IO.print("address|review|sign --network " ++ network(chain) ++ " [--path PATH] [--approve CODE]\nDefault path: " ++ default_path(chain) ++ "\nReview first. Sign requires the code from review. Use disposable test keys only.")
    case Con{cmd, Con{flag, Con{net, Nil{}}}}:
      account(chain, cmd, flag, net, default_path(chain))
    case Con{cmd, Con{flag, Con{net, Con{+opt, Con{value, Nil{}}}}}}:
      option(String.eq(opt, "--approve"), chain, cmd, flag, net, opt, value)
    case Con{cmd, Con{flag, Con{net, Con{opt, Con{path, Con{approval, Con{code, Nil{}}}}}}}}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--path"), "Expected --path")
        approve(chain, cmd, flag, net, path, approval, code)
    case _:
      IO.die(Unit, 2, "Expected address|review|sign --network " ++ network(chain) ++ " [--path PATH] [--approve CODE]")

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
