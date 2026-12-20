import Base
import ./rules.bend as R
import ./facts.bend as F
import ./quote.bend as Q

# Newest first in memory. The log stores the oldest line first.
type Entry is Data:
  Entry{time: Nat, asset: String, amount: Word(256n), fee: Word(256n), code: String, points: List<&2, String>}

def Entries() -> Data:
  List<&2, Entry>

def last(xs: Entries) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Entry{t, _, _, _, _, _} <> _:
      t

def unseen(pair: Map<&2, Unit> & Bool) -> Bool:
  (_, found) = pair
  Bool.not(found)

def Points() -> Data:
  List<&2, String>

def outpoint(parts: Points) -> Bool:
  match parts:
    case [txid, +vout]:
      R.hex(txid, 64n) && R.decimal_text(vout) && Maybe.is_some(&2, U32, U32.read(vout))
    case _:
      False{}

def ordered(ps: Points, prev: String) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case +p <> rest:
      String.is_lt(prev, p) && outpoint(String.split(p, ':')) && ordered(rest, p)

def points_ok(id: String, +ps: Points) -> Bool:
  List.is_empty(&2, String, ps) || (String.starts_with(id, "btc:") && ordered(ps, ""))

def valid(xs: Entries, +seen: Map<&2, Unit>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Entry{+t, +id, _, _, +code, ps} <> +rest:
      points_ok(id, ps) && R.hex(code, 64n) && Q.identified(String.split(id, ':')) && Nat.is_le(String.length(Nat.show(t)), 10n) &&
        Nat.is_le(last(rest), t) && unseen(Map.has(&2, Unit, seen, code)) && valid(rest, Map.put(&2, Unit, seen, code, Unit{}))

def suffix(code: String, ps: Points) -> String:
  match ps:
    case Nil{}:
      code
    case p <> rest:
      code ++ (" " ++ String.join(p <> rest, ","))

def line(e: Entry) -> String:
  Entry{t, id, w, fee, code, ps} = e
  Nat.show(t) ++ (" " ++ (id ++ (" " ++ (F.decimal(w) ++ (" " ++ (F.decimal(fee) ++ (" " ++ suffix(code, ps))))))))

def lines(xs: Entries, acc: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      acc
    case e <> rest:
      lines(rest, line(e) <> acc)

def show(xs: Entries) -> String:
  String.join(lines(xs, [""]), "\n")

def fields(time: Maybe<&2, Nat>, id: String, amount: Maybe<&2, Word(256n)>, cost: Maybe<&2, Word(256n)>, code: String, ps: Points) -> Maybe<&2, Entry>:
  match time amount cost:
    case Some{t} Some{w} Some{fee}:
      Some{Entry{t, id, w, fee, code, ps}}
    case _ _ _:
      None{}

def entry(parts: List<&2, String>) -> Maybe<&2, Entry>:
  match parts:
    case [t, id, amount, fee, code]:
      fields(Nat.read(t), id, R.limit(amount), R.limit(fee), code, [])
    case [t, id, amount, fee, code, ps]:
      fields(Nat.read(t), id, R.limit(amount), R.limit(fee), code, String.split(ps, ','))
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

def native(parts: List<&2, String>) -> String:
  match parts:
    case family <> net <> _:
      Q.native(family ++ ":" ++ net)
    case _:
      ""

# A zero fee has no separate budget.
def target(+id: String, fee: Word(256n)) -> String:
  Bool.pick(Unit -> String, Cmp.is_eq(Word.cmp(256n, fee, Word.zero(256n))), _ => id, _ => native(String.split(id, ':')))(Unit{})

def asset(e: Entry) -> String:
  Entry{_, id, _, _, _, _} = e
  id

def points(e: Entry) -> Points:
  Entry{_, _, _, _, _, ps} = e
  ps

def live(e: Entry, now: Nat) -> Bool:
  Entry{t, _, _, _, _, _} = e
  active(t, now)

def has(ps: Points, +p: String) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case x <> rest:
      String.eq(x, p) || has(rest, p)

def shares(xs: Points, +ys: Points) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case x <> rest:
      has(ys, x) || shares(rest, ys)

def included(xs: Points, +ys: Points) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> rest:
      has(ys, x) && included(rest, ys)

def conflicts(+a: Entry, +b: Entry) -> Bool:
  String.eq(asset(a), asset(b)) && shares(points(a), points(b))

def debit(e: Entry, +id: String, +now: Nat) -> Maybe<&2, Word(256n)>:
  Entry{+t, +name, w, +fee, _, _} = e
  include(Bool.and(String.eq(target(name, fee), id), active(t, now)), fee,
    include(Bool.and(String.eq(name, id), active(t, now)), w, Some{Word.zero(256n)}))

def higher(a: Maybe<&2, Word(256n)>, b: Maybe<&2, Word(256n)>) -> Maybe<&2, Word(256n)>:
  match a b:
    case Some{+x} Some{+y}:
      Some{Bool.pick(Word(256n), Cmp.is_le(Word.cmp(256n, x, y)), y, x)}
    case _ _:
      None{}

def consider(hit: Bool, subset: Bool, amount: Unit -> Maybe<&2, Word(256n)>, tail: Unit -> Maybe<&2, Word(256n)>) -> Maybe<&2, Word(256n)>:
  match hit:
    case False{}:
      tail(Unit{})
    case True{}:
      match subset:
        case False{}:
          None{}
        case True{}:
          higher(amount(Unit{}), tail(Unit{}))

def prior(xs: Entries, +e: Entry, +id: String, +now: Nat) -> Maybe<&2, Word(256n)>:
  match xs:
    case Nil{}:
      Some{Word.zero(256n)}
    case +k <> rest:
      consider(live(k, now) && conflicts(k, e), included(points(k), points(e)),
        _ => debit(k, id, now), _ => prior(rest, e, id, now))

def credit(+xs: Entries, +e: Entry, id: String, +now: Nat) -> Maybe<&2, Word(256n)>:
  Bool.pick(Unit -> Maybe<&2, Word(256n)>, List.is_empty(&2, String, points(e)) || Bool.not(live(e, now)),
    _ => None{}, _ => prior(xs, e, id, now))(Unit{})

def delta(+w: Word(256n), discount: Maybe<&2, Word(256n)>) -> Word(256n):
  match discount:
    case None{}:
      w
    case Some{+b}:
      Bool.pick(Unit -> Word(256n), Cmp.is_le(Word.cmp(256n, b, w)), _ => Word.sub(256n, w, b), _ => Word.zero(256n))(Unit{})

def charge(amount: Maybe<&2, Word(256n)>, discount: Maybe<&2, Word(256n)>, sum: Maybe<&2, Word(256n)>) -> Maybe<&2, Word(256n)>:
  match amount:
    case None{}:
      None{}
    case Some{w}:
      F.add(delta(w, discount), sum)

def used(xs: Entries, +id: String, +now: Nat) -> Maybe<&2, Word(256n)>:
  match xs:
    case Nil{}:
      Some{Word.zero(256n)}
    case +e <> +rest:
      charge(debit(e, id, now), credit(rest, e, id, now), used(rest, id, now))

type Identity is Data:
  Fresh{}
  Same{}
  Conflict{}

def lookup(xs: Entries, +id: String, +w: Word(256n), +fee: Word(256n), +code: String) -> Identity:
  match xs:
    case Nil{}:
      Fresh{}
    case Entry{_, name, amount, cost, key, _} <> rest:
      Bool.pick(Unit -> Identity, String.eq(key, code),
        _ => Bool.pick(Identity, String.eq(name, id) && Cmp.is_eq(Word.cmp(256n, amount, w)) && Cmp.is_eq(Word.cmp(256n, cost, fee)), Same{}, Conflict{}),
        _ => lookup(rest, id, w, fee, code))(Unit{})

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

def both(payment: Outcome, fee: Unit -> Outcome) -> Outcome:
  match payment:
    case Append{}:
      fee(Unit{})
    case other:
      other

def budgets(same: Bool, +next: Entries, +t: Nat, id: String, native_id: String, daily: Word(256n), budget: Word(256n)) -> Outcome:
  match same:
    case True{}:
      check(used(next, id, t), daily)
    case False{}:
      both(check(used(next, id, t), daily), _ => check(used(next, native_id, t), budget))

def decide(ok: Bool, key: Identity, fresh: Unit -> Outcome) -> Outcome:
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
          fresh(Unit{})

def reserve(+xs: Entries, daily: Word(256n), budget: Word(256n), e: Entry) -> Outcome:
  Entry{+t, +id, +w, +fee, +code, ps} = e
  +dest = target(id, fee)
  decide(Nat.is_le(last(xs), t), lookup(xs, id, w, fee, code), _ =>
    budgets(String.eq(id, dest), Entry{t, id, w, fee, code, ps} <> xs, t, id, dest, daily, budget))

def apply(result: Outcome, xs: Entries, e: Entry) -> Entries:
  match result:
    case Append{}:
      e <> xs
    case Duplicate{}:
      xs
    case Refuse{_}:
      xs
