import Base
import ./ledger.bend as L
import ./rules.bend as R
import ./facts.bend as F
import ./state.bend as State
import ./clock.bend as Clock
import ../input.bend as Input
import bend-kit-files@0.5.0.0/files.bend as Fs

def path(r: R.Rules) -> IO(String):
  +id = R.signer(r)
  do IO<String>:
    Input.check(R.identity(id), "Invalid policy signer")
    base : String <- State.home()
    return base ++ "/usage/" ++ id ++ ".log"

def parsed(result: Result<&1, &1, U32 & String, String>, size: U32) -> Maybe<&2, L.Entries>:
  match result:
    case Fail{_}:
      None{}
    case Done{+s}:
      Bool.pick(Unit -> Maybe<&2, L.Entries>, Nat.is_eq(String.length(s), U32.to_nat(size)), _ => L.parse(s), _ => None{})(Unit{})

def finish(pair: File & Result<&1, &1, U32 & String, String>, size: U32) -> IO(Maybe<&2, L.Entries>):
  (file, result) = pair
  do IO<Maybe<&2, L.Entries>>:
    File.close(file)
    return parsed(result, size)

def opened(result: Result<&1, &1, U32 & String, File>, +size: U32) -> IO(Maybe<&2, L.Entries>):
  match result:
    case Fail{_}:
      IO.pure(Maybe<&2, L.Entries>, None{})
    case Done{f}:
      do IO<Maybe<&2, L.Entries>>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, U32.add(size, 1))
        finish(pair, size)

def read(info: Result<&1, &1, U32 & String, Fs.Info>, file: String) -> IO(Maybe<&2, L.Entries>):
  match info:
    case Done{Fs.Info{Fs.Regular{}, (0, +size), _}}:
      Bool.pick(Unit -> IO(Maybe<&2, L.Entries>), U32.is_lt(size, 4294967295), _ =>
        do IO<Maybe<&2, L.Entries>>:
          result : Result<&1, &1, U32 & String, File> <- File.open(file, "r")
          opened(result, size), _ => IO.pure(Maybe<&2, L.Entries>, None{}))(Unit{})
    case _:
      IO.pure(Maybe<&2, L.Entries>, None{})

def load(+file: String) -> IO(Maybe<&2, L.Entries>):
  do IO<Maybe<&2, L.Entries>>:
    info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(file)
    read(info, file)

def limit(rule: Maybe<&2, R.Asset>) -> Maybe<&2, Word(256n)>:
  match rule:
    case None{}:
      None{}
    case Some{R.Asset{_, _, _, _, daily, _}}:
      R.amount(daily)

def decide(xs: Maybe<&2, L.Entries>, daily: Maybe<&2, Word(256n)>, e: L.Entry) -> L.Outcome:
  match xs:
    case None{}:
      L.Refuse{"missing or invalid usage ledger"}
    case Some{entries}:
      match daily:
        case None{}:
          L.Refuse{"missing daily limit"}
        case Some{cap}:
          L.reserve(entries, cap, e)

def errors(result: L.Outcome) -> List<&2, String>:
  match result:
    case L.Refuse{reason}:
      [reason]
    case _:
      []

def explain(+rules: R.Rules, +id: String, w: Word(256n), code: String, t: Nat) -> IO(List<&2, String>):
  do IO<List<&2, String>>:
    file : String <- path(rules)
    xs : Maybe<&2, L.Entries> <- load(file)
    return errors(decide(xs, limit(R.find(rules, id)), L.Entry{t, id, w, code}))

def acquire(result: Result<&1, &1, U32 & String, File>, lock: String) -> IO(Unit):
  match result:
    case Fail{_}:
      IO.die(Unit, 1, "Cannot acquire usage lock: " ++ lock)
    case Done{f}:
      File.close(f)

def commit(result: L.Outcome, file: String, e: L.Entry) -> IO(Unit):
  match result:
    case L.Append{}:
      do IO<Unit>:
        f : File <- IO.try(File, File.open(file, "a"))
        pair : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, L.line(e) ++ "\n")
        State.close(pair)
    case _:
      IO.pure(Unit, Unit{})

def require(result: L.Outcome) -> IO(Unit):
  match result:
    case L.Refuse{why}:
      IO.die(Unit, 1, why)
    case _:
      IO.pure(Unit, Unit{})

def reserve(+rules: R.Rules, +id: String, w: Word(256n), +code: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(R.hex(code, 64n), "Invalid review code")
    +file : String <- path(rules)
    result : Result<&1, &1, U32 & String, File> <- File.open(file ++ ".lock", "x")
    acquire(result, file ++ ".lock")
    xs : Maybe<&2, L.Entries> <- load(file)
    t : Nat <- Clock.now()
    +e : L.Entry = L.Entry{t, id, w, code}
    +answer : L.Outcome = decide(xs, limit(R.find(rules, id)), e)
    commit(answer, file, e)
    IO.try(Unit, Fs.remove(file ++ ".lock"))
    require(answer)

def report(assets: List<&2, R.Asset>, +xs: L.Entries, +t: Nat) -> IO(Unit):
  match assets:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case R.Asset{+id, _, _, _, R.Units{daily}, _} <> rest:
      do IO<Unit>:
        sum : Word(256n) <- Input.require(Word(256n), L.used(xs, id, t), "daily total overflow")
        IO.print(id ++ " used " ++ F.decimal(sum) ++ " daily " ++ daily)
        report(rest, xs, t)

def show(id: String) -> IO(Unit):
  do IO<Unit>:
    found : Maybe<&2, R.Rules> <- State.load(id)
    +rules : R.Rules <- Input.require(R.Rules, found, "No spending policy enrolled")
    file : String <- path(rules)
    m : Maybe<&2, L.Entries> <- load(file)
    +xs : L.Entries <- Input.require(L.Entries, m, "missing or invalid usage ledger")
    +t : Nat <- Clock.now()
    Input.check(Nat.is_le(L.last(xs), t), "clock earlier than last reservation")
    report(R.assets(rules), xs, t)
