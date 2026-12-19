import Base
import ./policy.bend as Policy
import ./spend/rules.bend as R
import ./spend/state.bend as State
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def finish(r: U32 & Array<U32>, next: String -> IO(Unit)) -> IO(Unit):
  (n, words) = r
  next(Bytes.to_hex(Bytes.Bytes{n, words}))

def digest(b: Bytes.Bytes) -> IO(U32 & Array<U32>):
  Bytes.Bytes{n, a} = b
  IO.try(U32 & Array<U32>, Crypto.sha256.words(n, a))

def review(header: String, b: Bytes.Bytes, next: String -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    IO.print_err(header)
    r : U32 & Array<U32> <- digest(b)
    finish(r, next)

def rules_digest(rules: R.Rules, next: String -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    result : U32 & Array<U32> <- digest(Bytes.from_string(R.show(rules)))
    finish(result, next)

def gate(mode: Policy.Mode, +request: Policy.Request, status: String, send: Unit -> IO(Unit)) -> IO(Unit):
  Policy.authorize(IO(Unit), request, mode, b => next => review(Policy.header(request) ++ "\n" ++ status, b, next),
    error => IO.die(Unit, 1, error), code => IO.print(code), send)

def decide(found: Maybe<&2, R.Rules>, mode: Policy.Mode, scope: String, signer: String, text: String, send: Unit -> IO(Unit)) -> IO(Unit):
  match found:
    case None{}:
      gate(mode, Policy.Request{scope, signer, text}, "No spending policy enrolled", send)
    case Some{rules}:
      rules_digest(rules, +hash => gate(mode, Policy.bound(scope, signer, text, hash), "Spending policy SHA-256: " ++ hash,
        _ => IO.die(Unit, 1, "Signing refused: this route cannot enforce the enrolled spending policy.")))

def authorize(mode: Policy.Mode, scope: String, +signer: String, text: String, send: Unit -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    found : Maybe<&2, R.Rules> <- State.load(signer)
    decide(found, mode, scope, signer, text, send)
