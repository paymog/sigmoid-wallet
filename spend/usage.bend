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

def funded(cap: Maybe<&2, Word(256n)>, budget: Maybe<&2, Word(256n)>, xs: L.Entries, e: L.Entry) -> L.Outcome:
  match cap budget:
    case None{} _:
      L.Refuse{"missing daily limit"}
    case Some{_} None{}:
      L.Refuse{"no native budget for fees"}
    case Some{daily} Some{native}:
      L.reserve(xs, daily, native, e)

def decide(xs: Maybe<&2, L.Entries>, +rules: R.Rules, e: L.Entry) -> L.Outcome:
  match xs:
    case None{}:
      L.Refuse{"missing or invalid usage ledger"}
    case Some{entries}:
      L.Entry{t, +id, w, +fee, code, +ps} = e
      +dest = L.target(id, fee)
      +cap = limit(R.find(rules, id))
      budget = Bool.pick(Unit -> Maybe<&2, Word(256n)>, String.eq(id, dest), _ => cap, _ => limit(R.find(rules, dest)))(Unit{})
      Bool.pick(Unit -> L.Outcome, L.points_ok(id, ps), _ => funded(cap, budget, entries, L.Entry{t, id, w, fee, code, ps}),
        _ => L.Refuse{"invalid spent outpoints"})(Unit{})

def preview(+rules: R.Rules, id: String, w: Word(256n), fee: Word(256n), code: String, t: Nat, ps: L.Points) -> IO(L.Outcome):
  do IO<L.Outcome>:
    file : String <- path(rules)
    xs : Maybe<&2, L.Entries> <- load(file)
    return decide(xs, rules, L.Entry{t, id, w, fee, code, ps})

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

def reserve(+rules: R.Rules, id: String, w: Word(256n), fee: Word(256n), +code: String, ps: L.Points) -> IO(L.Outcome):
  do IO<L.Outcome>:
    Input.check(R.hex(code, 64n), "Invalid review code")
    +file : String <- path(rules)
    result : Result<&1, &1, U32 & String, File> <- File.open(file ++ ".lock", "x")
    acquire(result, file ++ ".lock")
    xs : Maybe<&2, L.Entries> <- load(file)
    t : Nat <- Clock.now()
    +e : L.Entry = L.Entry{t, id, w, fee, code, ps}
    +answer : L.Outcome = decide(xs, rules, e)
    commit(answer, file, e)
    IO.try(Unit, Fs.remove(file ++ ".lock"))
    return answer

def report(assets: List<&2, R.Asset>, +xs: L.Entries, +t: Nat) -> IO(Unit):
  match assets:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case R.Asset{+id, _, _, _, R.Units{daily}, _} <> rest:
      do IO<Unit>:
        sum : Word(256n) <- Input.require(Word(256n), L.used(xs, id, t), "daily total overflow")
        IO.print(id ++ " used " ++ F.decimal(sum) ++ " daily " ++ daily)
        report(rest, xs, t)

def networks(rs: List<&2, R.Rules>, +xs: L.Entries, +t: Nat) -> IO(Unit):
  match rs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case r <> rest:
      do IO<Unit>:
        report(R.assets(r), xs, t)
        networks(rest, xs, t)

def show(+id: String) -> IO(Unit):
  do IO<Unit>:
    rules : List<&2, R.Rules> <- State.all(id)
    base : String <- State.home()
    file : String = base ++ "/usage/" ++ id ++ ".log"
    m : Maybe<&2, L.Entries> <- load(file)
    +xs : L.Entries <- Input.require(L.Entries, m, "missing or invalid usage ledger")
    +t : Nat <- Clock.now()
    Input.check(Nat.is_le(L.last(xs), t), "clock earlier than last reservation")
    networks(rules, xs, t)
