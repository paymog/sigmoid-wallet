import Base
import ./input.bend as Input

def outcome(-A: Data, -B: Type, -R: Type, result: Result<&2, &2, String, A>, next: A -> IO(B), k: B -> IO.OP<R>) -> IO.OP<R>:
  match result:
    case Fail{error}:
      Halt{1, error}
    case Done{value}:
      next(value, R, k)

def result(-A: Data, -B: Type, -R: Type, +r: Result<&2, &2, String, A>, -next: A -> IO(B), -k: B -> IO.OP<R>) ->
  {IO.bind(A, B, Input.accepted(A, r), next, R, k) == outcome(A, B, R, r, next, k) : IO.OP<R>}:
  match r:
    case Fail{_}:
      {==}
    case Done{_}:
      {==}

def as_result(-A: Data, m: Maybe<&2, A>, error: String) -> Result<&2, &2, String, A>:
  match m:
    case None{}:
      Fail{error}
    case Some{value}:
      Done{value}

def optional(-A: Data, -B: Type, -R: Type, m: Maybe<&2, A>, +error: String, -next: A -> IO(B), -k: B -> IO.OP<R>) ->
  {IO.bind(A, B, Input.require(A, m, error), next, R, k) == outcome(A, B, R, as_result(A, m, error), next, k) : IO.OP<R>}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

def guard(-B: Type, -R: Type, +ok: Bool, +error: String, -next: Unit -> IO(B), -k: B -> IO.OP<R>) ->
  {IO.bind(Unit, B, Input.check(ok, error), next, R, k) == outcome(Unit, B, R, Bool.pick(Result<&2, &2, String, Unit>, ok, Done{Unit{}}, Fail{error}), next, k) : IO.OP<R>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}
