import Base
import ./policy.bend as Policy
import ./spend/decision.bend as G
import ./spend/explain.bend as Explain
import ./spend/usage.bend as Usage
import ./spend/ledger.bend as L
import ./input.bend as Input
import ./spend/rules.bend as R
import ./spend/state.bend as State
import ./spend/trusted.bend as Trusted
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def finish(r: U32 & Array<U32>, next: String -> IO(Unit)) -> IO(Unit):
  (n, words) = r
  next(Bytes.to_hex(Bytes.Bytes{n, words}))


def review(header: String, b: Bytes.Bytes, next: String -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    IO.print_err(header)
    r : U32 & Array<U32> <- Trusted.digest(b)
    finish(r, next)

def rules_digest(rules: R.Rules, next: String -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    result : U32 & Array<U32> <- Trusted.digest(Bytes.from_string(R.show(rules)))
    finish(result, next)

def refuse(errors: G.Reasons) -> IO(Unit):
  IO.die(Unit, 1, String.join(errors, "\n"))

def publish(errors: G.Reasons, code: String) -> IO(Unit):
  match errors:
    case Nil{}:
      do IO<Unit>:
        IO.print_err("Spending policy: allowed")
        IO.print(code)
    case +x <> +xs:
      do IO<Unit>:
        IO.print_err(String.join(x <> xs, "\n"))
        Input.check(List.is_empty(&2, String, xs) && String.eq(x, "second approval required"), "Spending policy refused")
        IO.print(code)

def sign(mode: Policy.Mode, +rules: R.Rules, e: Maybe<&2, G.Evidence>, next: G.Reasons -> L.Outcome -> IO(Unit)) -> IO(Unit):
  match mode:
    case Policy.Review{}:
      IO.die(Unit, 1, "Review cannot reserve")
    case Policy.Sign{+code}:
      Explain.evaluate(Unit, e, rules, code, refuse, id => w => fee => _ => ps => Usage.reserve(rules, id, w, fee, code, ps), next)

def enrolled(+mode: Policy.Mode, +request: Policy.Request, hash: String, +rules: R.Rules, +e: Maybe<&2, G.Evidence>, send: Unit -> IO(Unit)) -> IO(Unit):
  G.authorize(IO(Unit), request, mode, b => next => review(Policy.header(request) ++ "\nSpending policy SHA-256: " ++ hash, b, next),
    error => IO.die(Unit, 1, error), +code => Explain.preview(e, rules, code, errors => publish(errors, code)),
    next => sign(mode, rules, e, next), refuse, send)

def decide(found: Maybe<&2, R.Rules>, mode: Policy.Mode, scope: String, signer: String, text: String, +e: Maybe<&2, G.Evidence>, send: Unit -> IO(Unit)) -> IO(Unit):
  match found:
    case None{}:
      +request : Policy.Request = Policy.Request{scope, signer, text}
      Policy.authorize(IO(Unit), request, mode, b => next => review(Policy.header(request) ++ "\nNo spending policy enrolled", b, next),
        error => IO.die(Unit, 1, error), IO.print, send)
    case Some{+rules}:
      rules_digest(rules, +hash => enrolled(mode, G.bound(e, scope, signer, text, hash), hash, rules, e, send))

def network(e: Maybe<&2, G.Evidence>) -> Maybe<&2, String>:
  match e:
    case None{}:
      None{}
    case Some{G.Evidence{facts, _, _}}:
      Some{State.network(facts)}

def authorize(mode: Policy.Mode, scope: String, +signer: String, text: String, +evidence: Maybe<&2, G.Evidence>, send: Unit -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    found : Maybe<&2, R.Rules> <- State.load(signer, network(evidence))
    decide(found, mode, scope, signer, text, evidence, send)
