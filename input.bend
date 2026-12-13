import Base

def require(-A: Data, m: Maybe<&2, A>, error: String) -> IO(A):
  match m:
    case Some{x}:
      IO.pure(A, x)
    case None{}:
      IO.die(A, 1, error)

def check(ok: Bool, error: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.die(Unit, 1, error)

def passphrase(r: Result<&1, &1, U32 & String, String>) -> IO(String):
  match r:
    case Done{s}:
      IO.pure(String, s)
    case Fail{(code, msg)}:
      do IO<String>:
        check(U32.is_eq(code, 2), "Cannot read SIGMOID_PASSPHRASE")
        return ""

def secrets() -> IO(String & String):
  do IO<String & String>:
    phrase : String <- IO.try(String, IO.get_env("SIGMOID_MNEMONIC"))
    r : Result<&1, &1, U32 & String, String> <- IO.get_env("SIGMOID_PASSPHRASE")
    pass : String <- passphrase(r)
    return (phrase, pass)

def finish(r: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  (f, result) = r
  do IO<String>:
    File.close(f)
    +s : String <- IO.pass(String, result)
    check(Nat.is_le(String.length(s), 1048576n), "Input exceeds 1 MiB")
    return String.trim(s)

def stdin() -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1048577)
    finish(r)
