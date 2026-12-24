import Base

type Observation is Data:
  Unknown{}
  Same{}
  Changed{}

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

def select(ok: Bool, report: String, at: String, observation: Observation) -> Binding:
  match ok:
    case False{}: Mismatch{}
    case True{}: Current{report, at, observation}

def bind(stored: String, current: String, name: String, plan: String, report: String, at: String, point: String, tip: String) -> Binding:
  select(String.eq(stored, current) && String.eq(name, plan), report, at, observe(point, tip))
