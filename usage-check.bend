import Base
import ./spend/usage.bend as Usage
import ./spend/ledger.bend as L
import ./spend/rules.bend as R
import ./spend/state.bend as State
import ./input.bend as Input

def points(args: List<String>) -> L.Points:
  match args:
    case Nil{}: []
    case p <> rest: p <> points(rest)

def network(parts: List<&2, String>) -> Maybe<&2, String>:
  match parts:
    case family <> net <> _:
      Some{family ++ ":" ++ net}
    case _:
      None{}

def run(args: List<String>) -> IO(Unit):
  match args:
    case _ <> id <> +asset <> amount <> fee <> code <> ps:
      do IO<Unit>:
        found : Maybe<&2, R.Rules> <- State.load(id, network(String.split(asset, ':')))
        rules : R.Rules <- Input.require(R.Rules, found, "No spending policy enrolled")
        w : Word(256n) <- Input.require(Word(256n), R.limit(amount), "Invalid amount")
        cost : Word(256n) <- Input.require(Word(256n), R.limit(fee), "Invalid fee")
        IO.bind(L.Outcome, Unit, Usage.reserve(rules, asset, w, cost, code, points(ps)), Usage.require)
    case _:
      IO.die(Unit, 2, "Expected signer, asset, amount, fee, code and optional outpoints")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
