import Base
import ./rules.bend as R
import ./facts.bend as F
import ./allow.bend as A
import ./attest.bend as Attest
import ./state.bend as State
import ../input.bend as Input

def message(reason: A.Reason) -> String:
  match reason:
    case A.WrongNetwork{}:
      "wrong network"
    case A.WrongSigner{}:
      "wrong signer"
    case A.UnknownAsset{}:
      "unknown asset"
    case A.ActionNotAllowed{}:
      "action not allowed"
    case A.RecipientNotAllowed{position}:
      "recipient not allowed at payment " ++ Nat.show(position)
    case A.NoPayment{}:
      "no payment"

def messages(xs: List<&2, A.Reason>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case reason <> rest:
      message(reason) <> messages(rest)

def checks(r: R.Rules, f: F.Facts) -> List<&2, String>:
  messages(A.check(r, f))

def report(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.print("allowed")
    case first <> rest:
      IO.die(Unit, 1, String.join(first <> rest, "\n"))

# Input.stdin trims whitespace, but the final LF is part of the facts.
def finish(pair: File & Result<&1, &1, U32 & String, String>) -> IO(F.Facts):
  (file, result) = pair
  do IO<F.Facts>:
    File.close(file)
    +text : String <- IO.pass(String, result)
    Input.check(Nat.is_le(String.length(text), 1048576n), "Input exceeds 1 MiB")
    Input.require(F.Facts, F.parse(text), "Invalid or non-canonical payment facts")

def run(id: String, code: String) -> IO(Unit):
  do IO<Unit>:
    found : Maybe<&2, R.Rules> <- State.load(id)
    +rules : R.Rules <- Input.require(R.Rules, found, "No spending policy enrolled")
    file : File <- IO.try(File, File.open("/dev/stdin", "r"))
    pair : File & Result<&1, &1, U32 & String, String> <- File.read(file, 1048577)
    +facts : F.Facts <- finish(pair)
    second : List<&2, String> <- Attest.explain(rules, facts, code)
    report(List.append(&2, String, checks(rules, facts), second))
