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

def assess(-T: Type, e: Maybe<&2, G.Evidence>, +r: R.Rules, +code: String, denied: G.Reasons -> IO(T),
    next: String -> Word(256n) -> Word(256n) -> Nat -> G.Reasons -> IO(T)) -> IO(T):
  G.check(IO(T), e, r, denied, +id => +w => fee => decide =>
    do IO<T>:
      quotes : C.Quotes <- Trusted.quotes(r, id)
      +found : Maybe<&2, D.Attestation> <- Attest.required(D.required(r, id, w), code)
      verified : Bool <- Attest.verify(R.approver(r), found)
      +now : Nat <- Clock.now()
      next(id)(w)(fee)(now)(decide(G.Context{now, quotes, code, found, verified})))

def evaluate(-T: Type, +e: Maybe<&2, G.Evidence>, +r: R.Rules, +code: String, denied: G.Reasons -> IO(T),
    reserve: String -> Word(256n) -> Word(256n) -> Nat -> L.Points -> IO(L.Outcome), next: G.Reasons -> L.Outcome -> IO(T)) -> IO(T):
  assess(T, e, r, code, denied, +id => +w => +fee => +now => +errors =>
    do IO<T>:
      out : L.Outcome <- Bool.pick(Unit -> IO(L.Outcome), List.is_empty(&2, String, errors),
        _ => reserve(id)(w)(fee)(now)(G.points(e)), _ => Usage.preview(r, id, w, fee, code, now, G.points(e)))(Unit{})
      next(errors, out))

def preview(e: Maybe<&2, G.Evidence>, +r: R.Rules, +code: String, next: G.Reasons -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    xs : G.Reasons <- evaluate(G.Reasons, e, r, code, errors => IO.pure(G.Reasons, errors),
      id => w => fee => now => ps => Usage.preview(r, id, w, fee, code, now, ps), errors => out => IO.pure(G.Reasons, G.finish(out, errors)))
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

def budget(cap: Maybe<&2, Word(256n)>, +id: String, xs: L.Entries, now: Nat) -> IO(Unit):
  match cap:
    case None{}:
      IO.print_err(id ++ " daily missing")
    case Some{daily}:
      do IO<Unit>:
        used : Word(256n) <- Input.require(Word(256n), L.used(xs, id, now), "daily total overflow")
        IO.print_err(id ++ " used " ++ F.decimal(used) ++ " daily " ++ F.decimal(daily))

def status(out: L.Outcome) -> String:
  match out:
    case L.Append{}:
      "would reserve"
    case L.Duplicate{}:
      "duplicate"
    case L.Refuse{_}:
      "refused"

def inspect(+r: R.Rules, limit: R.Units, code: String, +id: String, +w: Word(256n), +fee: Word(256n), +now: Nat, +errors: G.Reasons) -> IO(Unit):
  R.Units{cap} = limit
  +target = L.target(id, fee)
  budget_id = Bool.pick(String, Cmp.is_eq(Word.cmp(256n, fee, Word.zero(256n))), "none", target)
  do IO<Unit>:
    IO.print_err("payment total " ++ F.decimal(w) ++ "\nfee cap " ++ cap ++ "\nfee budget " ++ budget_id)
    IO.print_err("allowlist, ceilings and second approval: " ++ Bool.pick(String, List.is_empty(&2, String, errors), "pass", "refused"))
    file : String <- Usage.path(r)
    found : Maybe<&2, L.Entries> <- Usage.load(file)
    +xs : L.Entries <- Input.require(L.Entries, found, "missing or invalid usage ledger")
    +out : L.Outcome = Usage.decide(Some{xs}, r, L.Entry{now, id, w, fee, code, []})
    budget(Usage.limit(R.find(r, id)), id, xs, now)
    Bool.pick(Unit -> IO(Unit), String.eq(id, target), _ => IO.pure(Unit, Unit{}),
      _ => budget(Usage.limit(R.find(r, target)), target, xs, now))(Unit{})
    IO.print_err("rolling limit: " ++ status(out))
    report(G.finish(out, errors))

def run(id: String, +code: String) -> IO(Unit):
  do IO<Unit>:
    file : File <- IO.try(File, File.open("/dev/stdin", "r"))
    pair : File & Result<&1, &1, U32 & String, String> <- File.read(file, 1048577)
    +facts : F.Facts <- finish(pair)
    found : Maybe<&2, R.Rules> <- State.load(id, Some{State.network(facts)})
    +rules : R.Rules <- Input.require(R.Rules, found, "No spending policy enrolled")
    IO.print_err("Signer approval key unknown. Cannot check self-approval or bind the supplied code to these facts.")
    IO.print_err(F.show(facts))
    assess(Unit, Some{G.Evidence{facts, "", []}}, rules, code, report,
      asset => amount => fee => now => errors => inspect(rules, R.fee(rules), code, asset, amount, fee, now, errors))
