import Base
import ./btc/cli.bend as Bitcoin
import ./input.bend as Input
import ./evm/cli.bend as Evm
import ./sol/cli.bend as Sol
import ./policy.bend as Policy
import ./keys.bend as Keys
import ./source.bend as Source
import ./spend/cli.bend as Spend

type Chain is Data:
  Eth{}
  Hype{}
  Solana{blockhash: String}

def network(chain: Chain) -> String:
  match chain:
    case Eth{}:
      "sepolia"
    case Hype{}:
      "testnet"
    case Solana{_}:
      "devnet"

def networks(chain: Chain) -> String:
  "mainnet|" ++ network(chain)

def select(+chain: Chain, flag: String, +name: String) -> IO(Bool):
  +mainnet = String.eq(name, "mainnet")
  do IO<Bool>:
    Input.check(String.eq(flag, "--network") && (mainnet || String.eq(name, network(chain))), "Expected --network " ++ networks(chain))
    return mainnet

def default_path(chain: Chain) -> String:
  match chain:
    case Solana{_}:
      "m/44'/501'/0'/0'"
    case _:
      "m/44'/60'/0'/0/0"

def execute(chain: Chain, action: Maybe<&2, Policy.Mode>, mainnet: Bool, path: String) -> IO(Unit):
  match chain:
    case Eth{}:
      Evm.run(action, False{}, mainnet, path)
    case Hype{}:
      Evm.run(action, True{}, mainnet, path)
    case Solana{blockhash}:
      Sol.run(action, mainnet, blockhash, path)

def account(+chain: Chain, +cmd: String, flag: String, net: String, +path: String) -> IO(Unit):
  +review = String.eq(cmd, "review")
  do IO<Unit>:
    Input.check(review || String.eq(cmd, "address"), "Expected address or review. To sign, add --approve CODE from review.")
    mainnet : Bool <- select(chain, flag, net)
    Input.bound_path(path)
    execute(chain, Bool.pick(Maybe<&2, Policy.Mode>, review, Some{Policy.Review{}}, None{}), mainnet, path)

def approve(+chain: Chain, cmd: String, flag: String, net: String, +path: String, opt: String, code: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(cmd, "sign") && String.eq(opt, "--approve"), "Expected sign with --approve CODE")
    mainnet : Bool <- select(chain, flag, net)
    Input.bound_path(path)
    execute(chain, Some{Policy.Sign{code}}, mainnet, path)

def option(approval: Bool, +chain: Chain, cmd: String, flag: String, net: String, opt: String, value: String) -> IO(Unit):
  match approval:
    case True{}:
      approve(chain, cmd, flag, net, default_path(chain), opt, value)
    case False{}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--path"), "Expected --path or --approve")
        account(chain, cmd, flag, net, value)

def usage(+chain: Chain) -> String:
  match chain:
    case Solana{_}:
      "address|review|sign --network " ++ networks(chain) ++ " [--blockhash HASH] [--path PATH] [--approve CODE]\nReview and sign require a recent blockhash from the selected cluster."
    case _:
      "address|review|sign --network " ++ networks(chain) ++ " [--path PATH] [--approve CODE]\nEVM input: 0x for native payments, erc20:0x for transfers, approve:0x for grants or revocations."

def options(+chain: Chain, cmd: String, flag: String, net: String, args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      account(chain, cmd, flag, net, default_path(chain))
    case Con{+opt, Con{value, Nil{}}}:
      option(String.eq(opt, "--approve"), chain, cmd, flag, net, opt, value)
    case Con{opt, Con{path, Con{approval, Con{code, Nil{}}}}}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--path"), "Expected --path")
        approve(chain, cmd, flag, net, path, approval, code)
    case _:
      IO.die(Unit, 2, usage(chain))

def solana(address: Bool, cmd: String, flag: String, net: String, args: List<String>) -> IO(Unit):
  match address:
    case True{}:
      options(Solana{""}, cmd, flag, net, args)
    case False{}:
      match args:
        case Con{"--blockhash", Con{hash, rest}}:
          options(Solana{hash}, cmd, flag, net, rest)
        case _:
          IO.die(Unit, 2, "Supply --blockhash HASH from the selected Solana cluster")

def route.options(chain: Chain, +cmd: String, flag: String, net: String, args: List<String>) -> IO(Unit):
  match chain:
    case Solana{_}:
      solana(String.eq(cmd, "address"), cmd, flag, net, args)
    case Eth{}:
      options(Eth{}, cmd, flag, net, args)
    case Hype{}:
      options(Hype{}, cmd, flag, net, args)

def run(+chain: Chain, args: List<String>) -> IO(Unit):
  match args:
    case Con{cmd, Nil{}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "--help"), "Specify --network " ++ networks(chain))
        IO.print(usage(chain) ++ "\nDefault path: " ++ default_path(chain) ++ "\nReview first. Sign requires the code from review. Enter the mnemonic and optional passphrase at the hidden prompts.")
    case Con{cmd, Con{flag, Con{net, rest}}}:
      route.options(chain, cmd, flag, net, rest)
    case _:
      IO.die(Unit, 2, usage(chain))

def route(btc: Bool, eth: Bool, sol: Bool, hype: Bool, help: Bool, args: List<String>) -> IO(Unit):
  match btc eth sol hype help:
    case True{} _ _ _ _:
      Bitcoin.run(args)
    case _ True{} _ _ _:
      run(Eth{}, args)
    case _ _ True{} _ _:
      run(Solana{""}, args)
    case _ _ _ True{} _:
      run(Hype{}, args)
    case _ _ _ _ True{}:
      IO.print("Usage: sigmoid create 12|24\n       sigmoid policy enroll FILE [--replace]\n       sigmoid policy show SIGNER\n       sigmoid <btc|eth|sol|hype> <command> [options]\nRun sigmoid <chain> --help for usage.")
    case _ _ _ _ _:
      IO.die(Unit, 2, "Unknown chain. Run sigmoid --help.")

def create(strength: Keys.Strength) -> IO(Unit):
  do IO<Unit>:
    words : String <- Keys.generate(strength)
    Source.confirm(words)

def select_command(+kind: String, rest: List<String>) -> IO(Unit):
  match kind:
    case "policy":
      Spend.run(rest)
    case _:
      route(String.eq(kind, "btc"), String.eq(kind, "eth"), String.eq(kind, "sol"), String.eq(kind, "hype"), String.eq(kind, "--help"), rest)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{"create", Con{"12", Nil{}}}}:
      create(Keys.Words12{})
    case Con{_, Con{"create", Con{"24", Nil{}}}}:
      create(Keys.Words24{})
    case Con{_, Con{"create", _}}:
      IO.die(Unit, 2, "Usage: sigmoid create 12|24")
    case Con{_, Con{chain, rest}}:
      select_command(chain, rest)
    case _:
      IO.die(Unit, 2, "Specify a chain. Run sigmoid --help.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
