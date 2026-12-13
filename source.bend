import Base
import ./input.bend as Input

def passphrase(r: Result<&1, &1, U32 & String, String>) -> IO(String):
  match r:
    case Done{s}:
      IO.pure(String, s)
    case Fail{(code, msg)}:
      do IO<String>:
        Input.check(U32.is_eq(code, 2), "Cannot read SIGMOID_PASSPHRASE")
        return ""

def secrets() -> IO(String & String):
  do IO<String & String>:
    phrase : String <- IO.try(String, IO.get_env("SIGMOID_MNEMONIC"))
    r : Result<&1, &1, U32 & String, String> <- IO.get_env("SIGMOID_PASSPHRASE")
    pass : String <- passphrase(r)
    return (phrase, pass)

# Base also trims vertical tab and form feed, which JSON forbids.
def valid_whitespace(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{+c}, rest}:
      Bool.and(Bool.not(Bool.or(U32.is_eq(c, 11), U32.is_eq(c, 12))), valid_whitespace(rest))

def finish(r: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  (f, result) = r
  do IO<String>:
    File.close(f)
    +s : String <- IO.pass(String, result)
    Input.check(Nat.is_le(String.length(s), 1048576n), "Input exceeds 1 MiB")
    Input.check(valid_whitespace(s), "Invalid transaction whitespace")
    return String.trim(s)

def stdin() -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open("/dev/stdin", "r"))
    r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1048577)
    finish(r)
