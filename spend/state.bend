import Base
import ./rules.bend as R
import ./network.bend as Network
import ./facts.bend as F
import ./decision.bend as G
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

def name(net: String) -> String:
  Network.encode(net) ++ ".rules"

def network(f: F.Facts) -> String:
  F.Facts{net, _, _, _, _, _} = f
  net

def folded(s: String) -> String:
  match s:
    case SNil{}: ""
    case SCon{Chr{+c}, rest}:
      SCon{Chr{Bool.pick(U32, U32.is_le(65, c) && U32.is_le(c, 90), U32.add(c, 32), c)}, folded(rest)}

def case_match(entries: List<&2, String>, +lower: String) -> Bool:
  match entries:
    case Nil{}: False{}
    case entry <> rest: String.eq(folded(entry), lower) || case_match(rest, lower)

# List the parent so a dangling signer link cannot count as no policy.
def directory(result: Result<&1, &1, U32 & String, List<&2, String>>, root: String, +id: String) -> IO(Maybe<&2, String>):
  match result:
    case Fail{(2, _)}:
      IO.pure(Maybe<&2, String>, None{})
    case Fail{(_, error)}:
      IO.die(Maybe<&2, String>, 1, error)
    case Done{+entries}:
      do IO<Maybe<&2, String>>:
        Input.check(Bool.not(List.contains(~String, ~String.eq, entries, id ++ ".rules")), "Legacy spending policy. Run policy enroll again with the original rules.")
        +exact : Bool = List.contains(~String, ~String.eq, entries, id)
        Input.check(exact || Bool.not(case_match(entries, folded(id))), "Spending policy signer case mismatch. Enroll under " ++ id)
        return Bool.pick(Maybe<&2, String>, exact, Some{root ++ "/" ++ id}, None{})

def locate(+id: String) -> IO(Maybe<&2, String>):
  do IO<Maybe<&2, String>>:
    Input.check(R.identity(id), "Invalid policy signer")
    base : String <- home()
    +root : String = base ++ "/policy"
    result : Result<&1, &1, U32 & String, List<&2, String>> <- Fs.list_dir(root)
    directory(result, root, id)

def checked(dir: String, id: String, +entry: String) -> IO(R.Rules):
  do IO<R.Rules>:
    +r : R.Rules <- file(dir ++ "/" ++ entry)
    Input.check(String.eq(R.signer(r), id), "Spending policy signer mismatch")
    Input.check(String.eq(name(R.network(r)), entry), "Spending policy network mismatch")
    return r

def add_network(parts: List<&2, String>, rest: List<&2, String>) -> List<&2, String>:
  match parts:
    case [stem, "rules"]: Network.encode(stem) <> rest
    case _: rest

def networks(files: List<&2, String>) -> List<&2, String>:
  match files:
    case Nil{}: []
    case entry <> rest: add_network(String.split(entry, '.'), networks(rest))

def separate(other: Maybe<&2, String>, +net: String, enrolling: Bool) -> IO(Unit):
  match other:
    case None{}: IO.pure(Unit, Unit{})
    case Some{+x}:
      IO.die(Unit, 1, Bool.pick(String, enrolling,
        "Cannot enroll " ++ net ++ " with " ++ x ++ " for one signer.",
        "Conflicting spending policies: " ++ name(net) ++ " and " ++ name(x) ++ ". Remove one file.") ++
        " Use a separate mnemonic or account for the test network.")

def lookup(found: Maybe<&2, String>, id: String, net: Maybe<&2, String>) -> IO(Maybe<&2, R.Rules>):
  match found:
    case None{}:
      IO.pure(Maybe<&2, R.Rules>, None{})
    case Some{+dir}:
      do IO<Maybe<&2, R.Rules>>:
        +network : String <- Input.require(String, net, G.missing())
        +entries : List<&2, String> <- IO.try(List<&2, String>, Fs.list_dir(dir))
        +entry : String = name(network)
        Input.check(List.contains(~String, ~String.eq, entries, entry), "wrong network: no spending policy for " ++ network)
        separate(Network.conflict(networks(entries), network), network, False{})
        rules : R.Rules <- checked(dir, id, entry)
        return Some{rules}

def load(+id: String, net: Maybe<&2, String>) -> IO(Maybe<&2, R.Rules>):
  do IO<Maybe<&2, R.Rules>>:
    found : Maybe<&2, String> <- locate(id)
    lookup(found, id, net)

def collect(entries: List<&2, String>, +dir: String, +id: String) -> IO(List<&2, R.Rules>):
  match entries:
    case Nil{}:
      IO.pure(List<&2, R.Rules>, [])
    case entry <> +rest:
      do IO<List<&2, R.Rules>>:
        +r : R.Rules <- checked(dir, id, entry)
        +net : String = R.network(r)
        separate(Network.conflict(networks(rest), net), net, False{})
        xs : List<&2, R.Rules> <- collect(rest, dir, id)
        return r <> xs

def all(+id: String) -> IO(List<&2, R.Rules>):
  do IO<List<&2, R.Rules>>:
    found : Maybe<&2, String> <- locate(id)
    +dir : String <- Input.require(String, found, "No spending policy enrolled")
    +entries : List<&2, String> <- IO.try(List<&2, String>, Fs.list_dir(dir))
    Input.check(Bool.not(List.is_empty(&2, String, entries)), "Empty spending policy directory")
    collect(entries, dir, id)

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

def install(exists: Bool, +dir: String, id: String, +entry: String, +text: String, replace: Bool) -> IO(Unit):
  match exists:
    case False{}:
      save(dir ++ "/" ++ entry, text)
    case True{}:
      +path = dir ++ "/" ++ entry
      do IO<Unit>:
        rules : R.Rules <- checked(dir, id, entry)
        Input.check(replace || String.eq(R.show(rules), text), "Different spending policy enrolled. Use --replace to change it.")
        save(path ++ ".new", text)
        IO.try(Unit, Fs.rename(path ++ ".new", path))

def initialize(legacy: Bool, enrolled: Bool, +base: String, +id: String, text: String) -> IO(Unit):
  match legacy enrolled:
    case True{} _:
      do IO<Unit>:
        old : R.Rules <- file(base ++ "/policy/" ++ id ++ ".rules")
        Input.check(String.eq(R.show(old), text), "Legacy spending policy differs. Enroll the original rules first.")
    case False{} True{}:
      IO.pure(Unit, Unit{})
    case False{} False{}:
      do IO<Unit>:
        IO.try(Unit, Fs.mkdir_all(base ++ "/usage"))
        save(base ++ "/usage/" ++ id ++ ".log", "")

def enroll(+r: R.Rules, replace: Bool) -> IO(Unit):
  +id = R.signer(r)
  +entry = name(R.network(r))
  +text = R.show(r)
  do IO<Unit>:
    +base : String <- home()
    +root : String = base ++ "/policy"
    +dir : String = root ++ "/" ++ id
    IO.try(Unit, Fs.mkdir_all(root))
    +entries : List<&2, String> <- IO.try(List<&2, String>, Fs.list_dir(root))
    +legacy : Bool = List.contains(~String, ~String.eq, entries, id ++ ".rules")
    initialize(legacy, List.contains(~String, ~String.eq, entries, id), base, id, text)
    IO.try(Unit, Fs.mkdir_all(dir))
    +files : List<&2, String> <- IO.try(List<&2, String>, Fs.list_dir(dir))
    separate(Network.conflict(networks(files), R.network(r)), R.network(r), True{})
    install(List.contains(~String, ~String.eq, files, entry), dir, id, entry, text, replace)
    Bool.pick(Unit -> IO(Unit), legacy, _ => IO.try(Unit, Fs.remove(dir ++ ".rules")), _ => IO.pure(Unit, Unit{}))(Unit{})
