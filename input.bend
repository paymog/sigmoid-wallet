import Base
import ./decoding.bend as Decoding
import ./decoding-json.bend as Json

def base64(s: String) -> Maybe<&2, List<&2, Nat>>:
  Decoding.base64(s)

def SpotField() -> Data:
  Json.SpotField

def spot_json(s: String) -> Maybe<&2, List<&2, SpotField>>:
  Json.parse(s)

def spot_field(xs: List<&2, SpotField>, name: String) -> Maybe<&2, String>:
  Json.lookup(xs, name)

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
    check(Nat.is_le(String.length(s), 1048576n), "Input exceeds 1 MiB")
    check(valid_whitespace(s), "Invalid transaction whitespace")
    return String.trim(s)

def file(path: String) -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open(path, "r"))
    r : File & Result<&1, &1, U32 & String, String> <- File.read(f, 1048577)
    finish(r)

def stdin() -> IO(String):
  file("/dev/stdin")

def accepted(-A: Data, result: Result<&2, &2, String, A>) -> IO(A):
  match result:
    case Done{value}:
      IO.pure(A, value)
    case Fail{error}:
      IO.die(A, 1, error)

def bounded(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}:
      True{}
    case Con{part, rest}:
      Bool.and(Nat.is_le(String.length(part), 11n), bounded(rest))

def bound_path(+path: String) -> IO(Unit):
  do IO<Unit>:
    check(Nat.is_le(String.length(path), 40n), "Path too long")
    check(bounded(String.split(path, '/')), "Path index too long")
