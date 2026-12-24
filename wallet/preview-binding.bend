import Base
import bend-kit-int@0.2.0.0/int.bend as Int

type Observation is Data:
  Unknown{}
  Same{}
  Changed{}
  Fresh{}
  Stale{}

type Binding is Data:
  Absent{}
  Mismatch{}
  Current{report: String, at: String, observation: Observation}

def compare(comparable: Bool, equal: Bool) -> Observation:
  match comparable equal:
    case False{} _: Unknown{}
    case True{} True{}: Same{}
    case True{} False{}: Changed{}

def observe(+point: String, +tip: String) -> Observation:
  compare(Bool.not(String.is_empty(point) || String.is_empty(tip)), String.eq(point, tip))

def stale(balance: Int.U64, simulation: Int.U64) -> Bool:
  Int.U64{x} = balance
  Int.U64{y} = simulation
  Cmp.is_lt(Word.cmp(64n, x, y))

def slot(+s: String) -> Maybe<&2, Int.U64>:
  do Maybe<&2, Int.U64>:
    +n : Int.U64 <- Bool.pick(Unit -> Maybe<&2, Int.U64>, Nat.is_le(String.length(s), 20n), _ => Int.U64.read(s), _ => None{})(Unit{})
    Bool.pick(Maybe<&2, Int.U64>, String.eq(Int.U64.show(n), s), Some{n}, None{})

def oldest(sol: Maybe<&2, Int.U64>, token: Maybe<&2, Int.U64>) -> String:
  match sol token:
    case Some{+x} Some{+y}: Int.U64.show(Bool.pick(Int.U64, stale(x,y), x, y))
    case _ _: ""

def slots(balance: Maybe<&2, Int.U64>, simulation: Maybe<&2, Int.U64>) -> Observation:
  match balance simulation:
    case Some{x} Some{y}: Bool.pick(Observation, stale(x,y), Stale{}, Fresh{})
    case _ _: Unknown{}

def select(ok: Bool, report: String, at: String, observation: Observation) -> Binding:
  match ok:
    case False{}: Mismatch{}
    case True{}: Current{report, at, observation}

def bind(stored: String, current: String, name: String, plan: String, report: String, at: String, observation: Observation) -> Binding:
  select(String.eq(stored, current) && String.eq(name, plan), report, at, observation)
