import Base
import ./rules.bend as R
import ./facts.bend as F
import ./quote.bend as Q

# Newest first in memory. The log stores the oldest line first.
type Entry is Data:
  Entry{time: Nat, asset: String, amount: Word(256n), code: String}

def Entries() -> Data:
  List<&2, Entry>

def last(xs: Entries) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Entry{t, _, _, _} <> _:
      t

def unseen(pair: Map<&2, Unit> & Bool) -> Bool:
  (_, found) = pair
  Bool.not(found)

def valid(xs: Entries, +seen: Map<&2, Unit>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Entry{+t, id, _, +code} <> +rest:
      R.hex(code, 64n) && Q.identified(String.split(id, ':')) && Nat.is_le(String.length(Nat.show(t)), 10n) &&
        Nat.is_le(last(rest), t) && unseen(Map.has(&2, Unit, seen, code)) && valid(rest, Map.put(&2, Unit, seen, code, Unit{}))

def line(e: Entry) -> String:
  Entry{t, id, w, code} = e
  Nat.show(t) ++ (" " ++ (id ++ (" " ++ (F.decimal(w) ++ (" " ++ code)))))

def lines(xs: Entries, acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      acc
    case e <> rest:
      lines(rest, line(e) <> acc)

def show(xs: Entries) -> String:
  String.join(lines(xs, [""]), "\n")

def fields(time: Maybe<&2, Nat>, id: String, amount: Maybe<&2, Word(256n)>, code: String) -> Maybe<&2, Entry>:
  match time amount:
    case Some{t} Some{w}:
      Some{Entry{t, id, w, code}}
    case _ _:
      None{}

def entry(parts: List<&2, String>) -> Maybe<&2, Entry>:
  match parts:
    case [t, id, amount, code]:
      fields(Nat.read(t), id, R.limit(amount), code)
    case _:
      None{}

def push(e: Maybe<&2, Entry>, xs: Maybe<&2, Entries>) -> Maybe<&2, Entries>:
  match e xs:
    case Some{x} Some{rest}:
      Some{x <> rest}
    case _ _:
      None{}

def decode(ls: List<&2, String>, acc: Maybe<&2, Entries>) -> Maybe<&2, Entries>:
  match ls:
    case [_]:
      acc
    case s <> next <> rest:
      decode(next <> rest, push(entry(String.split(s, ' ')), acc))
    case Nil{}:
      None{}

def accept(ok: Bool, xs: Entries) -> Maybe<&2, Entries>:
  match ok:
    case True{}:
      Some{xs}
    case False{}:
      None{}

def verify(m: Maybe<&2, Entries>, s: String) -> Maybe<&2, Entries>:
  match m:
    case None{}:
      None{}
    case Some{+xs}:
      accept(Bool.and(valid(xs, MTip{}), String.eq(show(xs), s)), xs)

def parse(+s: String) -> Maybe<&2, Entries>:
  verify(decode(String.lines(s), Some{[]}), s)

# Call only at or after last(xs).
def active(t: Nat, now: Nat) -> Bool:
  Nat.is_lt(now, Nat.add(t, 86400n))

def include(yes: Bool, w: Word(256n), sum: Maybe<&2, Word(256n)>) -> Maybe<&2, Word(256n)>:
  match yes:
    case False{}:
      sum
    case True{}:
      F.add(w, sum)

def used(xs: Entries, +id: String, +now: Nat) -> Maybe<&2, Word(256n)>:
  match xs:
    case Nil{}:
      Some{Word.zero(256n)}
    case Entry{t, name, w, _} <> rest:
      include(Bool.and(String.eq(name, id), active(t, now)), w, used(rest, id, now))

type Identity is Data:
  Fresh{}
  Same{}
  Conflict{}

def lookup(xs: Entries, +id: String, +w: Word(256n), +code: String) -> Identity:
  match xs:
    case Nil{}:
      Fresh{}
    case Entry{_, name, amount, key} <> rest:
      Bool.pick(Unit -> Identity, String.eq(key, code),
        _ => Bool.pick(Identity, String.eq(name, id) && Cmp.is_eq(Word.cmp(256n, amount, w)), Same{}, Conflict{}),
        _ => lookup(rest, id, w, code))(Unit{})

type Outcome is Data:
  Refuse{reason: String}
  Duplicate{}
  Append{}

def compare(ok: Bool) -> Outcome:
  match ok:
    case True{}:
      Append{}
    case False{}:
      Refuse{"daily limit exceeded"}

def check(sum: Maybe<&2, Word(256n)>, daily: Word(256n)) -> Outcome:
  match sum:
    case None{}:
      Refuse{"daily total overflow"}
    case Some{w}:
      compare(Cmp.is_le(Word.cmp(256n, w, daily)))

def decide(ok: Bool, key: Identity, xs: Entries, daily: Word(256n), id: String, t: Nat, w: Word(256n)) -> Outcome:
  match ok:
    case False{}:
      Refuse{"clock earlier than last reservation"}
    case True{}:
      match key:
        case Conflict{}:
          Refuse{"conflicting reservation identity"}
        case Same{}:
          Duplicate{}
        case Fresh{}:
          check(F.add(w, used(xs, id, t)), daily)

def reserve(+xs: Entries, daily: Word(256n), e: Entry) -> Outcome:
  Entry{+t, +id, +w, code} = e
  decide(Nat.is_le(last(xs), t), lookup(xs, id, w, code), xs, daily, id, t, w)

def apply(result: Outcome, xs: Entries, e: Entry) -> Entries:
  match result:
    case Append{}:
      e <> xs
    case Duplicate{}:
      xs
    case Refuse{_}:
      xs
