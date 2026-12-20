import Base
import ./rules.bend as R
import ./facts.bend as F
import ./allow.bend as A
import ./ceiling.bend as C
import ./second.bend as D
import ./ledger.bend as L
import ../policy.bend as P
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

type Evidence is Data:
  Evidence{facts: F.Facts, own: String, points: L.Points}

def points(e: Maybe<&2, Evidence>) -> L.Points:
  match e:
    case None{}: []
    case Some{Evidence{_, _, ps}}: ps

type Context is Data:
  Context{now: Nat, quotes: C.Quotes, code: String, attestation: Maybe<&2, D.Attestation>, verified: Bool}

def Reasons() -> Data:
  List<&2, String>

def record(+facts: String, text: String) -> String:
  Nat.show(String.length(facts)) ++ ("\n" ++ (facts ++ text))

def bound(e: Maybe<&2, Evidence>, scope: String, signer: String, text: String, digest: String) -> P.Request:
  match e:
    case None{}:
      P.bound(scope, signer, text, digest)
    case Some{Evidence{f, _, _}}:
      P.bound(scope, signer, record(F.show(f), text), digest)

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

def messages(xs: List<&2, A.Reason>, rest: Reasons) -> List<&2, String>:
  match xs:
    case Nil{}:
      rest
    case reason <> tail:
      message(reason) <> messages(tail, rest)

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

def reasons(xs: C.Errors, rest: Reasons) -> List<&2, String>:
  match xs:
    case Nil{}:
      rest
    case reason <> tail:
      ceiling(reason) <> reasons(tail, rest)

def missing() -> String:
  "this route supplies no payment facts; cannot enforce the enrolled spending policy"

def limits(+rules: R.Rules, +id: String, +w: Word(256n), fee: Word(256n), own: String, ctx: Context) -> Reasons:
  Context{+now, quotes, code, found, verified} = ctx
  reasons(C.check(rules, id, w, fee, now, quotes), D.decide(rules, id, w, code, now, own, found, verified))

def charge(-T: Type, sum: Maybe<&2, Word(256n)>, errors: List<&2, A.Reason>, rules: R.Rules, +id: String, +fee: Word(256n), own: String,
    denied: Reasons -> T, load: String -> Word(256n) -> Word(256n) -> (Context -> Reasons) -> T) -> T:
  match sum:
    case None{}:
      denied(messages(errors, ["payment total overflow"]))
    case Some{+w}:
      load(id)(w)(fee)(ctx => messages(errors, limits(rules, id, w, fee, own, ctx)))

def check(-T: Type, e: Maybe<&2, Evidence>, +rules: R.Rules, denied: Reasons -> T, load: String -> Word(256n) -> Word(256n) -> (Context -> Reasons) -> T) -> T:
  match e:
    case None{}:
      denied([missing()])
    case Some{Evidence{+facts, own, _}}:
      F.Facts{_, _, _, id, xs, fee} = facts
      charge(T, F.total(xs), A.check(rules, facts), rules, id, fee, own, denied, load)

def finish(out: L.Outcome, errors: Reasons) -> Reasons:
  match out:
    case L.Refuse{why}:
      List.append(&2, String, errors, [why])
    case L.Append{}:
      errors
    case L.Duplicate{}:
      errors

def dispatch(-T: Type, errors: Reasons, refuse: Reasons -> T, send: Unit -> T) -> T:
  match errors:
    case Nil{}:
      send(Unit{})
    case x <> xs:
      refuse(x <> xs)

def authorize(-T: Type, r: P.Request, mode: P.Mode, hash: Bytes.Bytes -> (String -> T) -> T, reject: String -> T, publish: String -> T,
    assess: (Reasons -> L.Outcome -> T) -> T, refuse: Reasons -> T, send: Unit -> T) -> T:
  P.authorize(T, r, mode, hash, reject, publish, _ => assess(errors => out => dispatch(T, finish(out, errors), refuse, send)))
