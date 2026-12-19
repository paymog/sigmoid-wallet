import Base
import ./ceiling.bend as C
import ./quote.bend as Q
import ./rules.bend as R
import ./state.bend as State
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import ../input.bend as Input
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-files@0.5.0.0/files.bend as Fs

def name(digest: U32 & Array<U32>) -> String:
  (n, words) = digest
  Bytes.to_hex(Bytes.Bytes{n, words})

def digest(bytes: Bytes.Bytes) -> IO(U32 & Array<U32>):
  Bytes.Bytes{n, words} = bytes
  IO.try(U32 & Array<U32>, Crypto.sha256.words(n, words))

def hashed(base: String, bytes: Bytes.Bytes) -> IO(String):
  do IO<String>:
    digest : U32 & Array<U32> <- digest(bytes)
    return base ++ "/quotes/" ++ name(digest) ++ ".quote"

def path(base: String, id: String) -> IO(String):
  hashed(base, Bytes.from_string(id))

def finish(pair: File & Result<&1, &1, U32 & String, String>, size: U32) -> IO(Q.Quote):
  (file, result) = pair
  do IO<Q.Quote>:
    File.close(file)
    +text : String <- IO.pass(String, result)
    Input.check(Nat.is_eq(String.length(text), U32.to_nat(size)), "Incomplete or non-ASCII quote")
    Input.require(Q.Quote, Q.parse(text), "Invalid or non-canonical quote")

def read(info: Fs.Info, path: String) -> IO(Q.Quote):
  match info:
    case Fs.Info{Fs.Regular{}, (hi, +size), _}:
      do IO<Q.Quote>:
        Input.check(U32.is_eq(hi, 0) && U32.is_le(size, 1024), "Quote exceeds 1 KiB")
        file : File <- IO.try(File, File.open(path, "r"))
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(file, 1025)
        finish(pair, size)
    case _:
      IO.die(Q.Quote, 1, "Quote must be a regular file")

def install(+source: String) -> IO(Unit):
  do IO<Unit>:
    info : Fs.Info <- IO.try(Fs.Info, Fs.stat(source))
    +q : Q.Quote <- read(info, source)
    +base : String <- State.home()
    IO.try(Unit, Fs.mkdir_all(base ++ "/quotes"))
    +file : String <- path(base, Q.asset(q))
    State.save(file ++ ".new", Q.show(q))
    IO.try(Unit, Fs.rename(file ++ ".new", file))

def lookup(result: Result<&1, &1, U32 & String, Fs.Info>, file: String) -> IO(Maybe<&2, Q.Quote>):
  match result:
    case Fail{(2, _)}:
      IO.pure(Maybe<&2, Q.Quote>, None{})
    case Fail{(_, error)}:
      IO.die(Maybe<&2, Q.Quote>, 1, error)
    case Done{info}:
      do IO<Maybe<&2, Q.Quote>>:
        q : Q.Quote <- read(info, file)
        return Some{q}

def load(base: String, id: String) -> IO(Maybe<&2, Q.Quote>):
  do IO<Maybe<&2, Q.Quote>>:
    +file : String <- path(base, id)
    result : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(file)
    lookup(result, file)

def pair(same: Bool, +payment: Maybe<&2, Q.Quote>, base: String, native: String) -> IO(C.Quotes):
  match same:
    case True{}:
      IO.pure(C.Quotes, C.Quotes{payment, payment})
    case False{}:
      do IO<C.Quotes>:
        fee : Maybe<&2, Q.Quote> <- load(base, native)
        return C.Quotes{payment, fee}

def required(off: Bool, +id: String, +native: String) -> IO(C.Quotes):
  match off:
    case True{}:
      IO.pure(C.Quotes, C.Quotes{None{}, None{}})
    case False{}:
      do IO<C.Quotes>:
        +base : String <- State.home()
        payment : Maybe<&2, Q.Quote> <- load(base, id)
        pair(String.eq(id, native), payment, base, native)

def quotes(+rules: R.Rules, id: String) -> IO(C.Quotes):
  required(C.disabled(R.fiat(rules)), id, Q.native(R.network(rules)))
