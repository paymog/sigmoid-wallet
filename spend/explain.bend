import Base
import ./rules.bend as R
import ./facts.bend as F
import ./ceiling.bend as C
import ./decision.bend as G
import ./ledger.bend as L
import ./second.bend as D
import ./clock.bend as Clock
import ./trusted.bend as Trusted
import ./usage.bend as Usage
import ./attest.bend as Attest
import ./state.bend as State
import ../input.bend as Input

def evaluate(-T: Type, e: Maybe<&2, G.Evidence>, +r: R.Rules, +code: String, denied: G.Reasons -> IO(T),
    reserve: String -> Word(256n) -> Word(256n) -> Nat -> IO(L.Outcome), next: G.Reasons -> L.Outcome -> IO(T)) -> IO(T):
  G.check(IO(T), e, r, denied, +id => +w => +fee => decide =>
    do IO<T>:
      quotes : C.Quotes <- Trusted.quotes(r, id)
      +found : Maybe<&2, D.Attestation> <- Attest.required(D.required(r, id, w), code)
      verified : Bool <- Attest.verify(R.approver(r), found)
      +now : Nat <- Clock.now()
      +errors : G.Reasons = decide(G.Context{now, quotes, code, found, verified})
      out : L.Outcome <- Bool.pick(Unit -> IO(L.Outcome), List.is_empty(&2, String, errors),
        _ => reserve(id)(w)(fee)(now), _ => Usage.preview(r, id, w, fee, code, now))(Unit{})
      next(errors, out))

def preview(e: Maybe<&2, G.Evidence>, +r: R.Rules, +code: String, next: G.Reasons -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    xs : G.Reasons <- evaluate(G.Reasons, e, r, code, errors => IO.pure(G.Reasons, errors),
      id => w => fee => now => Usage.preview(r, id, w, fee, code, now), errors => out => IO.pure(G.Reasons, G.finish(out, errors)))
    next(xs)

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

def run(id: String, +code: String) -> IO(Unit):
  do IO<Unit>:
    found : Maybe<&2, R.Rules> <- State.load(id)
    +rules : R.Rules <- Input.require(R.Rules, found, "No spending policy enrolled")
    file : File <- IO.try(File, File.open("/dev/stdin", "r"))
    pair : File & Result<&1, &1, U32 & String, String> <- File.read(file, 1048577)
    +facts : F.Facts <- finish(pair)
    IO.print_err("Signer approval key unknown. Cannot check self-approval or bind the supplied code to these facts.")
    preview(Some{G.Evidence{facts, ""}}, rules, code, report)
