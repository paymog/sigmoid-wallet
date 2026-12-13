import Base
import ./policy.bend as Policy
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

def authorize(mode: Policy.Mode, scope: String, signer: String, text: String, send: Unit -> IO(Unit)) -> IO(Unit):
  +request : Policy.Request = Policy.Request{scope, signer, text}
  Policy.authorize(IO(Unit), request, mode, b => next => review(Policy.header(request), b, next),
    error => IO.die(Unit, 1, error), code => IO.print(code), send)
