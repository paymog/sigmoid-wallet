import Base
import ./wallet/account.bend as Account
import ./wallet/profile.bend as Profile
import ./wallet/core.bend as Core
import ./wallet/quote.bend as Quote
import ./decoding.bend as Decode

def usage() -> String:
  "Usage: sigmoid-wallet inspect <btc|eth|sol|hype> --network NETWORK ADDRESS\nsigmoid-wallet btc check --network NETWORK --port PORT --cookie FILE\n" ++ Profile.usage()

def show(result: Maybe<&2, Account.Account>) -> IO(Unit):
  match result:
    case None{}:
      IO.die(Unit, 1, "Invalid public address or unsupported network")
    case Some{Account.Account{chain, network, address, kind, payload}}:
      IO.print(chain ++ ":" ++ network ++ " " ++ kind ++ " " ++ address ++ "\n" ++ Decode.hex_encode(payload))

def run(args: List<String>) -> IO(Unit):
  match args:
    case [_, "btc", "fees", "--network", network, "--port", port, "--cookie", cookie, mode, value]:
      Quote.run(network, port, cookie, mode, value)
    case [_, "btc", "check", "--network", network, "--port", port, "--cookie", cookie]:
      Core.check(network, port, cookie)
    case Con{_, Con{"--db", Con{file, args_tail}}}:
      Profile.run(args_tail, file)
    case Con{_, Con{"--help", Nil{}}}:
      IO.print(usage())
    case Con{_, Con{"inspect", Con{chain, Con{"--network", Con{net, Con{address, Nil{}}}}}}}:
      show(Account.inspect(chain, net, address))
    case _:
      IO.die(Unit, 2, usage())

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
