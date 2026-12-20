import Base
import ./approval.bend as Approval
import ./policy.bend as P
import ./spend/decision.bend as G
import ./spend/explain.bend as Explain
import ./spend/facts.bend as F
import ./input.bend as Input

def evidence(path: String, own: String) -> IO(Maybe<&2, G.Evidence>):
  match path:
    case "-":
      IO.pure(Maybe<&2, G.Evidence>, None{})
    case file:
      do IO<Maybe<&2, G.Evidence>>:
        f : File <- IO.try(File, File.open(file, "r"))
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1048577)
        facts : F.Facts <- Explain.finish(pair)
        return Some{G.Evidence{facts, own, []}}

def run(args: List<String>) -> IO(Unit):
  match args:
    case [_, scope, signer, path, own, +code]:
      do IO<Unit>:
        e : Maybe<&2, G.Evidence> <- evidence(path, own)
        text : String <- Input.stdin()
        mode : P.Mode = Bool.pick(P.Mode, String.eq(code, "review"), P.Review{}, P.Sign{code})
        Approval.authorize(mode, scope, signer, text, e, _ => IO.print("signed"))
    case _:
      IO.die(Unit, 2, "Expected scope, signer, facts path or -, own key and review or code")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
