import Base
import ./rules.bend as R
import ../input.bend as Input
import bend-kit-files@0.5.0.0/files.bend as Fs

def resolve(env: Result<&1, &1, U32 & String, String>) -> IO(String):
  match env:
    case Done{path}:
      IO.pure(String, path)
    case Fail{(2, _)}:
      do IO<String>:
        +path : String <- IO.try(String, IO.get_env("HOME"))
        Input.check(Bool.not(String.is_empty(path)), "Empty HOME")
        return path ++ "/.sigmoid"
    case Fail{(_, error)}:
      IO.die(String, 1, error)

def home() -> IO(String):
  do IO<String>:
    env : Result<&1, &1, U32 & String, String> <- IO.get_env("SIGMOID_HOME")
    +path : String <- resolve(env)
    Input.check(Bool.not(String.is_empty(path)), "Empty SIGMOID_HOME")
    return path

def finish(pair: File & Result<&1, &1, U32 & String, String>, size: U32) -> IO(R.Rules):
  (f, result) = pair
  do IO<R.Rules>:
    File.close(f)
    +text : String <- IO.pass(String, result)
    Input.check(Nat.is_eq(String.length(text), U32.to_nat(size)), "Incomplete or non-ASCII spending policy")
    Input.require(R.Rules, R.parse(text), "Invalid or non-canonical spending policy")

def read(info: Fs.Info, path: String) -> IO(R.Rules):
  match info:
    case Fs.Info{Fs.Regular{}, (hi, +size), _}:
      do IO<R.Rules>:
        Input.check(U32.is_eq(hi, 0) && U32.is_le(size, 16384), "Spending policy exceeds 16 KiB")
        f : File <- IO.try(File, File.open(path, "r"))
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, 16385)
        finish(pair, size)
    case _:
      IO.die(R.Rules, 1, "Spending policy must be a regular file")

def file(+path: String) -> IO(R.Rules):
  do IO<R.Rules>:
    info : Fs.Info <- IO.try(Fs.Info, Fs.stat(path))
    read(info, path)

# A dangling policy symlink also returns ENOENT from stat.
def absent(result: Result<&1, &1, U32 & String, List<&2, String>>, +name: String) -> IO(Maybe<&2, R.Rules>):
  match result:
    case Fail{(2, _)}:
      IO.pure(Maybe<&2, R.Rules>, None{})
    case Fail{(_, error)}:
      IO.die(Maybe<&2, R.Rules>, 1, error)
    case Done{entries}:
      do IO<Maybe<&2, R.Rules>>:
        Input.check(Bool.not(List.contains(~String, ~String.eq, entries, name)), "Unreadable spending policy")
        return None{}

def lookup(result: Result<&1, &1, U32 & String, Fs.Info>, dir: String, +id: String) -> IO(Maybe<&2, R.Rules>):
  match result:
    case Fail{(2, _)}:
      do IO<Maybe<&2, R.Rules>>:
        entries : Result<&1, &1, U32 & String, List<&2, String>> <- Fs.list_dir(dir)
        absent(entries, id ++ ".rules")
    case Fail{(_, error)}:
      IO.die(Maybe<&2, R.Rules>, 1, error)
    case Done{info}:
      do IO<Maybe<&2, R.Rules>>:
        +rules : R.Rules <- read(info, dir ++ "/" ++ id ++ ".rules")
        Input.check(String.eq(R.signer(rules), id), "Spending policy signer mismatch")
        return Some{rules}

def load(+id: String) -> IO(Maybe<&2, R.Rules>):
  do IO<Maybe<&2, R.Rules>>:
    Input.check(R.identity(id), "Invalid policy signer")
    +base : String <- home()
    result : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(base ++ "/policy/" ++ id ++ ".rules")
    lookup(result, base ++ "/policy", id)

def close(pair: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (f, result) = pair
  do IO<Unit>:
    File.close(f)
    IO.pass(Unit, result)

def save(path: String, text: String) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open(path, "x"))
    pair : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, text)
    close(pair)

def install(old: Maybe<&2, R.Rules>, +path: String, +text: String, replace: Bool) -> IO(Unit):
  match old:
    case None{}:
      save(path, text)
    case Some{rules}:
      do IO<Unit>:
        Input.check(replace || String.eq(R.show(rules), text), "Different spending policy enrolled. Use --replace to change it.")
        save(path ++ ".new", text)
        IO.try(Unit, Fs.rename(path ++ ".new", path))

def initialize(old: Maybe<&2, R.Rules>, +base: String, id: String) -> IO(Unit):
  match old:
    case Some{_}:
      IO.pure(Unit, Unit{})
    case None{}:
      do IO<Unit>:
        IO.try(Unit, Fs.mkdir_all(base ++ "/usage"))
        save(base ++ "/usage/" ++ id ++ ".log", "")

def enroll(+r: R.Rules, replace: Bool) -> IO(Unit):
  +id = R.signer(r)
  do IO<Unit>:
    +base : String <- home()
    IO.try(Unit, Fs.mkdir_all(base ++ "/policy"))
    +old : Maybe<&2, R.Rules> <- load(id)
    initialize(old, base, id)
    install(old, base ++ "/policy/" ++ id ++ ".rules", R.show(r), replace)
