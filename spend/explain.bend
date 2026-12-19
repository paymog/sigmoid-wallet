import Base
import ./rules.bend as R
import ./facts.bend as F
import ./allow.bend as A
import ./ceiling.bend as C
import ./clock.bend as Clock
import ./trusted.bend as Trusted
import ./usage.bend as Usage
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

def side(s: C.Side) -> String:
  match s:
    case C.Payment{}:
      "payment"
    case C.Fee{}:
      "fee"

def ceiling(reason: C.Reason) -> String:
  match reason:
    case C.NoRule{}:
      "missing payment cap"
    case C.BadCap{s}:
      "invalid " ++ side(s) ++ " cap"
    case C.Above{s}:
      side(s) ++ " exceeds cap"
    case C.Missing{s}:
      "missing " ++ side(s) ++ " quote"
    case C.Invalid{s}:
      "invalid " ++ side(s) ++ " quote"
    case C.WrongAsset{s}:
      side(s) ++ " quote has wrong asset"
    case C.WrongCurrency{s}:
      side(s) ++ " quote has wrong currency"
    case C.Expired{s}:
      side(s) ++ " quote expired"
    case C.Early{s}:
      side(s) ++ " quote not yet valid"
    case C.Overflow{s}:
      side(s) ++ " valuation overflow"
    case C.FiatAbove{s}:
      side(s) ++ " exceeds fiat cap"

def reasons(xs: C.Errors) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case reason <> rest:
      ceiling(reason) <> reasons(rest)

def ceilings(+rules: R.Rules, facts: F.Facts, code: String) -> IO(List<&2, String>):
  F.Facts{_, _, _, +id, xs, fee} = facts
  do IO<List<&2, String>>:
    +total : Word(256n) <- Input.require(Word(256n), F.total(xs), "payment total overflow")
    quotes : C.Quotes <- Trusted.quotes(rules, id)
    +now : Nat <- Clock.now()
    daily : List<&2, String> <- Usage.explain(rules, id, total, code, now)
    return List.append(&2, String, reasons(C.check(rules, id, total, fee, now, quotes)), daily)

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
    limits : List<&2, String> <- ceilings(rules, facts, code)
    second : List<&2, String> <- Attest.explain(rules, facts, code)
    report(List.append(&2, String, messages(A.check(rules, facts)), List.append(&2, String, limits, second)))
