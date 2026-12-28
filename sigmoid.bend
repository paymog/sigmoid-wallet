import Base
import ./btc/cli.bend as Bitcoin
import ./input.bend as Input
import ./evm/cli.bend as Evm
import ./evm/typed-cli.bend as Typed
import ./evm/vote-cli.bend as Vote
import ./evm/intent.bend as I
import ./sol/cli.bend as Sol
import ./policy.bend as Policy
import ./keys.bend as Keys
import ./source.bend as Source
import ./spend/cli.bend as Spend

type Chain is Data:
  EvmChain{command: String, test: String, pins: Evm.Pins}
  Solana{trust: Sol.Trust}

def network(chain: Chain) -> String:
  match chain:
    case EvmChain{_, test, _}:
      test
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
    case EvmChain{_, _, _}:
      "m/44'/60'/0'/0/0"

def execute(chain: Chain, action: Maybe<&2, Policy.Mode>, net: String, mainnet: Bool, path: String) -> IO(Unit):
  match chain:
    case EvmChain{command, _, pins}:
      do IO<Unit>:
        network : I.Network <- Input.require(I.Network, I.lookup(command ++ ":" ++ net), "Unsupported EVM network")
        Evm.run(pins, action, network, path)
    case Solana{trust}:
      Sol.run(action, mainnet, trust, path)

def account(+chain: Chain, +cmd: String, flag: String, +net: String, +path: String) -> IO(Unit):
  +review = String.eq(cmd, "review")
  do IO<Unit>:
    Input.check(review || String.eq(cmd, "address"), "Expected address or review. To sign, add --approve CODE from review.")
    mainnet : Bool <- select(chain, flag, net)
    Input.bound_path(path)
    execute(chain, Bool.pick(Maybe<&2, Policy.Mode>, review, Some{Policy.Review{}}, None{}), net, mainnet, path)

def approve(+chain: Chain, cmd: String, flag: String, +net: String, +path: String, opt: String, code: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(String.eq(cmd, "sign") && String.eq(opt, "--approve"), "Expected sign with --approve CODE")
    mainnet : Bool <- select(chain, flag, net)
    Input.bound_path(path)
    execute(chain, Some{Policy.Sign{code}}, net, mainnet, path)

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
      "address|review|sign --network " ++ networks(chain) ++ " [--blockhash HASH | --nonce ACCOUNT --nonce-value VALUE] [--path PATH] [--approve CODE]\nReview and sign require a trusted recent blockhash or a nonce account and value. Prefix durable transfers with nonce: or nonce:spl:."
    case EvmChain{_, _, _}:
      "address|review|sign --network " ++ networks(chain) ++ " [--vault ADDRESS --asset ADDRESS] [--path PATH] [--approve CODE]\nEVM input: 0x for native payments, erc20:0x for transfers, approve:0x for grants or revocations, swap:0x for Uniswap v3 swaps (Ethereum mainnet only). Vault deposits and redemptions require vault:0x and both address flags."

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

def nonce(account: String, cmd: String, flag: String, net: String, args: List<String>) -> IO(Unit):
  match args:
    case opt <> value <> rest:
      do IO<Unit>:
        Input.check(String.eq(opt, "--nonce-value"), "Expected --nonce-value VALUE")
        options(Solana{Sol.Durable{account, value}}, cmd, flag, net, rest)
    case _: IO.die(Unit, 2, "Expected --nonce-value VALUE")

def solana(address: Bool, +cmd: String, +flag: String, +net: String, args: List<String>) -> IO(Unit):
  match address:
    case True{}:
      options(Solana{Sol.Recent{""}}, cmd, flag, net, args)
    case False{}:
      match args:
        case +opt <> +value <> rest:
          do IO<Unit>:
            Input.check(String.eq(opt, "--blockhash") || String.eq(opt, "--nonce"), "Expected --blockhash or --nonce")
            Bool.pick(List<String> -> IO(Unit), String.eq(opt, "--nonce"),
              xs => nonce(value, cmd, flag, net, xs),
              xs => options(Solana{Sol.Recent{value}}, cmd, flag, net, xs))(rest)
        case _:
          IO.die(Unit, 2, "Supply --blockhash HASH or --nonce ACCOUNT --nonce-value VALUE")

def evm.options(+command: String, +test: String, +cmd: String, +flag: String, +net: String, args: List<String>) -> IO(Unit):
  match args:
    case +opt <> +value <> +other <> +asset <> rest:
      Bool.pick(List<String> -> IO(Unit), String.eq(opt, "--vault"), xs => do IO<Unit>:
        Input.check(String.eq(other, "--asset") && (String.eq(cmd, "review") || String.eq(cmd, "sign")), "Expected review or sign with --vault ADDRESS --asset ADDRESS")
        v : I.Octets <- Typed.pin(value, "Invalid vault address")
        a : I.Octets <- Typed.pin(asset, "Invalid asset address")
        options(EvmChain{command, test, Evm.Vault{v, a}}, cmd, flag, net, xs),
        xs => options(EvmChain{command, test, Evm.NoPins{}}, cmd, flag, net, opt <> value <> other <> asset <> xs))(rest)
    case _: options(EvmChain{command, test, Evm.NoPins{}}, cmd, flag, net, args)

def route.options(chain: Chain, +cmd: String, flag: String, net: String, args: List<String>) -> IO(Unit):
  match chain:
    case Solana{_}:
      solana(String.eq(cmd, "address"), cmd, flag, net, args)
    case EvmChain{command, test, _}:
      evm.options(command, test, cmd, flag, net, args)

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

def create(strength: Keys.Strength) -> IO(Unit):
  do IO<Unit>:
    words : String <- Keys.generate(strength)
    Source.confirm(words)

def select_command(+kind: String, rest: List<String>) -> IO(Unit):
  match kind:
    case "typed": Typed.run(rest)
    case "vote": Vote.run(rest)
    case "policy":
      Spend.run(rest)
    case "btc": Bitcoin.run(rest)
    case "eth": run(EvmChain{"eth", "sepolia", Evm.NoPins{}}, rest)
    case "base": run(EvmChain{"base", "sepolia", Evm.NoPins{}}, rest)
    case "hype": run(EvmChain{"hype", "testnet", Evm.NoPins{}}, rest)
    case "sol": run(Solana{Sol.Recent{""}}, rest)
    case "--help":
      IO.print("Usage: sigmoid create 12|24\n       sigmoid typed < message.json (print the EIP-712 digest only)\n       " ++ Vote.usage() ++ "\n       sigmoid policy enroll FILE [--replace]\n       sigmoid policy show SIGNER\n       sigmoid <btc|eth|base|sol|hype> <command> [options]\nRun sigmoid <chain> --help for usage.")
    case _:
      IO.die(Unit, 2, "Unknown chain. Run sigmoid --help.")

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{"create", Con{"12", Nil{}}}}:
      create(Keys.Words12{})
    case Con{_, Con{"create", Con{"24", Nil{}}}}:
      create(Keys.Words24{})
    case Con{_, Con{"create", _}}:
      IO.die(Unit, 2, "Usage: sigmoid create 12|24\n       sigmoid typed < message.json (print the EIP-712 digest only)")
    case Con{_, Con{chain, rest}}:
      select_command(chain, rest)
    case _:
      IO.die(Unit, 2, "Specify a chain. Run sigmoid --help.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
