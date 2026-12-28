import Base
import ./wallet/handoff.bend as Handoff
import ./wallet/account.bend as Account
import ./wallet/profile.bend as Profile
import ./wallet/core.bend as Core
import ./wallet/quote.bend as Quote
import ./wallet/descriptors.bend as Descriptors
import ./wallet/device.bend as Device
import ./wallet/combine.bend as Combine
import ./wallet/multisig.bend as Multisig
import ./wallet/reserve.bend as Reserve
import ./wallet/discover.bend as Discover
import ./wallet/sync.bend as Sync
import ./wallet/report.bend as Report
import ./wallet/paycheck.bend as Pay
import ./wallet/units.bend as Units
import ./wallet/choose.bend as Choose
import ./wallet/build.bend as Build
import ./wallet/prepare.bend as Prepare
import ./wallet/reconcile.bend as Reconcile
import ./wallet/coins.bend as Coins
import ./wallet/cpfp.bend as Cpfp
import ./wallet/preflight.bend as Preflight
import ./wallet/broadcast.bend as Broadcast
import ./wallet/tracking.bend as Tracking
import ./wallet/restore.bend as Restore
import ./wallet/bump.bend as Bump
import ./wallet/evm.bend as Evm
import ./wallet/evm-sync.bend as EvmSync
import ./wallet/swap.bend as Swap
import ./wallet/vault.bend as Vault
import ./wallet/vault-pay.bend as VaultPay
import ./wallet/swap-pay.bend as SwapPay
import ./wallet/erc20.bend as ERC
import ./wallet/allowances.bend as Allowances
import ./wallet/token-pay.bend as TokenPay
import ./wallet/evm-pay.bend as EvmPay
import ./wallet/evm-prepare-batch.bend as EvmBatch
import ./wallet/evm-preview.bend as EvmPreview
import ./wallet/evm-speed-up.bend as Speed
import ./wallet/evm-submit.bend as EvmSubmit
import ./wallet/sol-sync.bend as SolSync
import ./wallet/sol-nonce.bend as Nonce
import ./wallet/sol-pay.bend as SolPay
import ./wallet/sol-preview.bend as SolPreview
import ./wallet/sol-submit.bend as SolSubmit
import ./wallet/spl.bend as Spl
import ./wallet/spl-pay.bend as SplPay
import ./wallet/hyper.bend as Hyper
import ./wallet/hyper-pay.bend as HyperPay
import ./wallet/hyper-submit.bend as HyperSubmit
import ./input.bend as Input
import ./decoding.bend as Decode

def usage() -> String:
  "Usage: sigmoid-wallet inspect <btc|eth|base|sol|hype> --network NETWORK ADDRESS\n" ++
  "Base mainnet and sepolia use the EVM commands for ETH, tokens and allowance changes.\n" ++
  "sigmoid-wallet btc check --network NETWORK --port PORT --cookie FILE\n" ++ Profile.usage() ++
  "\nsigmoid-wallet --db FILE prepare NAME --network NETWORK --port PORT --cookie FILE PLAN (--rate SAT_VB | --blocks TARGET) MAX_FEE_SAT [--only POINTS] (ADDRESS BTC ... | --batch FILE)\nCSV: address,amount,reference (BTC, 128 payments, 24 KiB)\nsigmoid-wallet --db FILE reconcile PLAN" ++
  "\nsigmoid-wallet --db FILE sol-nonce NAME PORT ID ADDRESS\nsigmoid-wallet --db FILE sol-nonce-show NAME ID\nsigmoid-wallet --db FILE sol-nonce-release PLAN\nsigmoid-wallet --db FILE sol-token-prepare NAME PORT PLAN ASSET OWNER UNITS FEE_CAP (BLOCKHASH | nonce:ID) [--compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS]" ++
  "\nsigmoid-wallet --db FILE sol-prepare NAME PORT PLAN (RECIPIENT LAMPORTS | --batch FILE) FEE_CAP (BLOCKHASH | nonce:ID) [--compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS]\nCSV: address,amount,reference (SOL, up to 9 decimal places, 1232-byte transaction)" ++
  "\nsigmoid-wallet --db FILE evm-allowance NAME PORT ID CONTRACT SPENDER\nsigmoid-wallet --db FILE evm-allowances NAME\n" ++ Allowances.reason() ++
  "\nsigmoid-wallet --db FILE " ++ VaultPay.usage() ++ "\nUse decimal base units and hex fees. The vault can pay less than the preview." ++
  "\nsigmoid-wallet --db FILE " ++ Vault.usage() ++ "\nRead an ERC-4626 vault at one block. Use contract addresses and decimal asset base units." ++
  "\nsigmoid-wallet --db FILE evm-swap-quote NAME PORT ID TOKEN_IN TOKEN_OUT FEE AMOUNT_IN BPS SECONDS\nEthereum mainnet only. Use contract addresses, fee per million, decimal base units, 0 to 500 basis points and 1 to 86400 seconds." ++
  "\nsigmoid-wallet --db FILE evm-swap-prepare NAME PORT PLAN QUOTE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET\nUse a fresh quote and hex fees. Approve the router separately with evm-approve." ++
  "\nsigmoid-wallet --db FILE evm-approve NAME PORT PLAN ID CONTRACT SPENDER UNITS PRIORITY MAX_FEE_PER_GAS GAS_BUDGET\nUse decimal base units, or 0 to revoke. Fees are hex quantities." ++
  "\nBase: GAS_BUDGET caps execution only. Keep twice the estimated data and operator fees available. The wallet checks again before sending. Confirmation means inclusion in a canonical block, not finality." ++
  "\nsigmoid-wallet --db FILE evm-prepare NAME PORT BATCH --batch FILE PRIORITY MAX_FEE_PER_GAS GAS_BUDGET\nCSV: address,amount,reference (ETH or HYPE, up to 18 places, 128 payments, 24 KiB). Hex fees in wei. The budget covers all rows.\n" ++ EvmBatch.warning() ++
  "\nsigmoid-wallet --db FILE evm-speed-up ORIGINAL PORT NEW_PLAN PRIORITY MAX_FEE_PER_GAS GAS_BUDGET" ++
  "\nsigmoid-wallet --db FILE evm-cancel ORIGINAL PORT NEW_PLAN PRIORITY MAX_FEE_PER_GAS GAS_BUDGET\nBoth commands support pending allowance changes. Balance previews do not."

def show(result: Maybe<&2, Account.Account>) -> IO(Unit):
  match result:
    case None{}:
      IO.die(Unit, 1, "Invalid public address or unsupported network")
    case Some{Account.Account{chain, network, address, kind, payload}}:
      IO.print(chain ++ ":" ++ network ++ " " ++ kind ++ " " ++ address ++ "\n" ++ Decode.hex_encode(payload))

type Bitcoin is Data:
  Broadcast{}
  Preflight{}
  Cpfp{}
  Bump{}
  Restore{}
  Prepare{}
  Sync{}
  Discover{}
  Receive{}
  Change{}
  Import{}
  Hardware{}
  Multisig{}

def bitcoin_command(cmd: String) -> Maybe<&2, Bitcoin>:
  match cmd:
    case "broadcast": Some{Broadcast{}}
    case "preflight": Some{Preflight{}}
    case "cpfp": Some{Cpfp{}}
    case "bump": Some{Bump{}}
    case "restore": Some{Restore{}}
    case "prepare": Some{Prepare{}}
    case "sync": Some{Sync{}}
    case "discover": Some{Discover{}}
    case "receive": Some{Receive{}}
    case "change": Some{Change{}}
    case "import-btc": Some{Import{}}
    case "import-hardware": Some{Hardware{}}
    case "import-multisig": Some{Multisig{}}
    case _: None{}

def bitcoin(cmd: Bitcoin, args: List<String>, file: String, name: String, network: String, port: String, cookie: String) -> IO(Unit):
  match cmd args:
    case Broadcast{} Nil{}:
      Broadcast.run(file, name, network, port, cookie)
    case Preflight{} Nil{}:
      Preflight.run(file, name, network, port, cookie)
    case Cpfp{} tail:
      Cpfp.run(tail, file, name, network, port, cookie)
    case Bump{} tail:
      Bump.run(tail, file, name, network, port, cookie)
    case Restore{} tail:
      Restore.run(tail, file, name, network, port, cookie)
    case Prepare{} tail:
      Prepare.run(tail, file, name, network, port, cookie)
    case Sync{} Con{wallet, Con{birthday, Con{gap, Nil{}}}}:
      Sync.run(file, name, network, port, cookie, wallet, birthday, gap)
    case Discover{} Con{wallet, Con{birthday, Con{gap, Nil{}}}}:
      Discover.run(file, name, network, port, cookie, wallet, birthday, gap)
    case Receive{} Nil{}:
      Reserve.run(file, name, network, port, cookie, False{})
    case Change{} Nil{}:
      Reserve.run(file, name, network, port, cookie, True{})
    case Import{} Con{receive, Con{change, Nil{}}}:
      Descriptors.load(file, name, network, port, cookie, receive, change, None{})
    case Hardware{} Con{receive, Con{change, Con{address, Nil{}}}}:
      Descriptors.load(file, name, network, port, cookie, receive, change, Some{address})
    case Multisig{} Con{receive, Con{change, Nil{}}}:
      Multisig.load(file, name, network, port, cookie, receive, change)
    case _ _:
      IO.die(Unit, 2, "Expected import-btc or import-multisig RECEIVE CHANGE, or import-hardware RECEIVE CHANGE ADDRESS")

def saved(plan: Bool, file: String, +cmd: String, name: String) -> IO(Unit):
  match plan:
    case True{}:
      Prepare.local(file, String.eq(cmd, "abandon"), name)
    case False{}:
      Report.run(file, cmd, name)

def plan_command(reconcile: Bool, export: Bool, signed: Bool, combine: Bool, file: String, +cmd: String, name: String) -> IO(Unit):
  match reconcile export signed combine:
    case True{} _ _ _: Reconcile.run(file, name)
    case _ True{} _ _: Device.run(file, name)
    case _ _ True{} _: Preflight.imported(file, name)
    case _ _ _ True{}: Combine.run(file, name)
    case _ _ _ _:
      saved(String.eq(cmd, "abandon") || String.eq(cmd, "export-psbt"), file, cmd, name)

def point_command(status: Bool, file: String, +cmd: String, name: String, id: String) -> IO(Unit):
  match status:
    case True{}:
      Tracking.run(file, name, id)
    case False{}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "freeze") || String.eq(cmd, "unfreeze"), "Expected freeze or unfreeze")
        Coins.run(String.eq(cmd, "freeze"), file, name, id)

def local(report: Bool, args: List<String>, file: String) -> IO(Unit):
  match report:
    case False{}:
      Profile.run(args, file)
    case True{}:
      match args:
        case [+cmd, name, id]:
          point_command(String.eq(cmd, "status"), file, cmd, name, id)
        case [+cmd, name]:
          plan_command(String.eq(cmd, "reconcile"), String.eq(cmd, "export-device"),
            String.eq(cmd, "import-signed"), String.eq(cmd, "combine"), file, cmd, name)
        case _:
          IO.die(Unit, 2, "Expected profile name")

def approve(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [name, port, plan, id, contract, spender, units, tip, cap, budget]:
      TokenPay.run(Some{contract}, [name,port,plan,id,spender,units,tip,cap,budget], file)
    case rest: EvmPay.invalid(rest, "Invalid wallet account command or arguments")

# A string pattern copies its fallback at every character. Keep the error outside the match.
def online(args: List<String>, file: String) -> Maybe<IO(Unit)>:
  match args:
    case ["hyper-prepare", name, port, id, dest, amount]: Some{HyperPay.run(file, name, port, id, dest, amount)}
    case ["hyper-submit", id, port]: Some{HyperSubmit.run(True{}, file, id, port)}
    case ["hyper-status", id, port]: Some{HyperSubmit.run(False{}, file, id, port)}
    case ["hyper-sync", name, port, start]: Some{Hyper.run(file, name, port, start)}
    case ["hyper-show", name]: Some{Hyper.local(file, name)}
    case ["sol-sync", name, port, limit]: Some{SolSync.run(file, name, port, limit)}
    case "sol-token-prepare" <> rest: Some{SplPay.run(rest, file)}
    case "sol-prepare" <> rest: Some{SolPay.run(rest, file)}
    case ["sol-preview", id, port]: Some{SolPreview.run(file, id, port)}
    case ["sol-submit", id, port]: Some{SolSubmit.run(True{}, file, id, port)}
    case ["sol-status", id, port]: Some{SolSubmit.run(False{}, file, id, port)}
    case ["sol-token", name, port, id, mint, account]: Some{Spl.run(file, name, port, id, mint, account)}
    case ["sol-token-show", name, id]: Some{Spl.local(file, name, id)}
    case ["sol-show", name]: Some{SolSync.local(file, name)}
    case ["evm-token", name, port, id, contract, scale]: Some{ERC.run(file, name, port, id, contract, scale)}
    case ["evm-allowance", name, port, id, contract, spender]: Some{ERC.allowance(file, name, port, id, contract, spender)}
    case ["evm-allowances", name]: Some{Allowances.local(file, name)}
    case ["evm-token-show", name, id]: Some{ERC.local(file, name, id)}
    case ["evm-sync", name, port, genesis, count]: Some{EvmSync.run(file, name, port, genesis, count)}
    case "evm-token-prepare" <> rest: Some{TokenPay.run(None{}, rest, file)}
    case "evm-approve" <> rest: Some{approve(rest, file)}
    case "hyper-deposit" <> rest: Some{EvmPay.deposit(rest, file)}
    case "evm-prepare" <> rest: Some{EvmBatch.dispatch(rest, file)}
    case ["evm-preview", id, port]: Some{EvmPreview.run(file, id, port)}
    case "evm-speed-up" <> rest: Some{Speed.run(False{}, rest, file)}
    case "evm-cancel" <> rest: Some{Speed.run(True{}, rest, file)}
    case ["evm-submit", id, port]: Some{EvmSubmit.run(True{}, file, id, port)}
    case ["evm-status", id, port]: Some{EvmSubmit.run(False{}, file, id, port)}
    case ["evm-show", name]: Some{Evm.local(file, name)}
    case _: None{}

def execute(action: Maybe<IO(Unit)>, error: Unit -> String) -> IO(Unit):
  match action:
    case Some{io}: io
    case None{}: IO.die(Unit, 2, error(Unit{}))

def account_cmd(remote: Bool, args: List<String>, file: String, +cmd: String) -> IO(Unit):
  match remote:
    case True{}: execute(online(cmd <> args, file), _ => "Invalid wallet account command or arguments")
    case False{}:
      local(String.eq(cmd, "reconcile") || String.eq(cmd, "freeze") || String.eq(cmd, "unfreeze") || String.eq(cmd, "balance") || String.eq(cmd, "history") || String.eq(cmd, "utxos") || String.eq(cmd, "abandon") || String.eq(cmd, "export-psbt") || String.eq(cmd, "export-device") || String.eq(cmd, "import-signed") || String.eq(cmd, "combine") || String.eq(cmd, "status"), cmd <> args, file)

def nonce_command(+cmd: String) -> Maybe<&2, Nonce.Command>:
  +show = Bool.pick(Maybe<&2, Nonce.Command>, String.eq(cmd, "sol-nonce-show"), Some{Nonce.Show{}}, None{})
  other = Bool.pick(Maybe<&2, Nonce.Command>, String.eq(cmd, "sol-nonce-release"), Some{Nonce.Release{}}, show)
  Bool.pick(Maybe<&2, Nonce.Command>, String.eq(cmd, "sol-nonce"), Some{Nonce.Register{}}, other)

def route(machine: Bool, nonce: Maybe<&2, Nonce.Command>, swap: Bool, +cmd: String, args: List<String>, file: String) -> IO(Unit):
  match machine nonce swap:
    case True{} _ _: Handoff.run(cmd, file, args)
    case _ Some{op} _: Nonce.run(op, file, args)
    case _ _ True{}:
      Bool.pick(String -> List<String> -> IO(Unit), String.eq(cmd,"evm-swap-prepare"), SwapPay.run, Swap.run)(file,args)
    case _ None{} False{}:
      Bool.pick(String -> List<String> -> IO(Unit), String.eq(cmd, "evm-vault"), Vault.run,
      Bool.pick(String -> List<String> -> IO(Unit), String.eq(cmd, "evm-vault-prepare"), VaultPay.run,
        f => xs => account_cmd(String.starts_with(cmd, "evm-") || String.starts_with(cmd, "sol-") || String.starts_with(cmd, "hyper-"), xs, f, cmd)))(file,args)

def node_flags(network: String, port: String, cookie: String) -> Bool:
  String.eq(network, "--network") && String.eq(port, "--port") && String.eq(cookie, "--cookie")

def node_usage() -> IO(Unit):
  IO.die(Unit, 2, "Expected NAME --network NETWORK --port PORT --cookie FILE")

def database(btc: Maybe<&2, Bitcoin>, args: List<String>, file: String, +cmd: String) -> IO(Unit):
  match btc:
    case None{}:
      route(String.eq(cmd, "validate-return") || String.eq(cmd, "submit-plan") || String.eq(cmd, "cosigners"), nonce_command(cmd), String.eq(cmd, "evm-swap-quote") || String.eq(cmd, "evm-swap-prepare"), cmd, args, file)
    case Some{op}:
      match args:
        case name <> n <> network <> p <> port <> c <> cookie <> rest:
          Bool.pick(Unit -> IO(Unit), node_flags(n, p, c),
            _ => bitcoin(op, rest, file, name, network, port, cookie), _ => node_usage())(Unit{})
        case _:
          node_usage()

def node(args: List<String>) -> IO(Unit):
  match args:
    case [cmd, n, network, p, port, c, cookie, mode, value]:
      Bool.pick(Unit -> IO(Unit), String.eq(cmd, "fees") && node_flags(n, p, c),
        _ => Quote.run(network, port, cookie, mode, value), _ => IO.die(Unit, 2, usage()))(Unit{})
    case [cmd, n, network, p, port, c, cookie]:
      Bool.pick(Unit -> IO(Unit), String.eq(cmd, "check") && node_flags(n, p, c),
        _ => Core.check(network, port, cookie), _ => IO.die(Unit, 2, usage()))(Unit{})
    case _:
      IO.die(Unit, 2, usage())

def run(args: List<String>) -> Maybe<IO(Unit)>:
  match args:
    case _ <> "build" <> rest: Some{Build.run(rest)}
    case _ <> "select" <> rest: Some{Choose.run(rest)}
    case _ <> "units" <> rest: Some{Units.run(rest)}
    case _ <> "payment" <> rest: Some{Pay.run(rest)}
    case _ <> "btc" <> rest: Some{node(rest)}
    case _ <> "--db" <> file <> +cmd <> rest:
      Some{database(bitcoin_command(cmd), rest, file, cmd)}
    case [_, "--help"]: Some{IO.print(usage())}
    case [_, "inspect", chain, "--network", net, address]:
      Some{show(Account.inspect(chain, net, address))}
    case _: None{}

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    execute(run(args), _ => usage())
