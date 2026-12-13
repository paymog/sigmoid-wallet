import Base
import ./policy.bend as Policy
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import ./input.bend as Input
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def refuse(mode: Policy.Mode, code: String) -> IO(Unit):
  match mode:
    case Policy.Review{}:
      IO.print(code)
    case Policy.Sign{_}:
      IO.die(Unit, 1, "Approval mismatch. Review this request again.")

def dispatch(ok: Bool, mode: Policy.Mode, code: String, send: Unit -> IO(Unit)) -> IO(Unit):
  match ok:
    case True{}:
      send(Unit{})
    case False{}:
      refuse(mode, code)

def finish(r: U32 & Array<U32>, +mode: Policy.Mode, send: Unit -> IO(Unit)) -> IO(Unit):
  (n, words) = r
  +code = Bytes.to_hex(Bytes.Bytes{n, words})
  dispatch(Policy.permits(mode, code), mode, code, send)

def ascii(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, rest}:
      Bool.and(U32.is_lt(c, 128), ascii(rest))

def digest(b: Bytes.Bytes) -> IO(U32 & Array<U32>):
  Bytes.Bytes{n, a} = b
  IO.try(U32 & Array<U32>, Crypto.sha256.words(n, a))

def authorize(mode: Policy.Mode, +scope: String, +signer: String, +text: String, send: Unit -> IO(Unit)) -> IO(Unit):
  +request : Policy.Request = Policy.Request{scope, signer, text}
  do IO<Unit>:
    Input.check(ascii(text), "Expected ASCII transaction input")
    Input.check(Policy.valid(request), "Invalid review scope or signer")
    IO.print_err(Policy.header(request))
    r : U32 & Array<U32> <- digest(Bytes.from_string(Policy.frame(request)))
    finish(r, mode, send)
