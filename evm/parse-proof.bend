import Base
import ./intent.bend as Intent

def OnDone(-A: Data, result: Intent.Parse(A), P: A -> Type) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{x}:
      P(x)

def bind(-A: Data, -B: Data, -P: A -> Type, -Q: B -> Type, +r: Intent.Parse(A), -f: A -> Intent.Parse(B), witness: OnDone(A, r, P), next: @+x:A -> P(x) -> OnDone(B, f(x), Q)) -> OnDone(B, Result.bind(&2, &2, String, A, B, r, f), Q):
  match r:
    case Fail{_}:
      Unit{}
    case Done{x}:
      next(x, witness)

def Checked(ok: Bool) -> Data:
  match ok:
    case False{}:
      Empty
    case True{}:
      Unit

def impossible(-A: Type, e: Empty) -> A:
  match e:

def nat_eq(+a: Nat, +b: Nat, h: Checked(Nat.is_eq(a, b))) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      impossible({a == b : Nat}, h)
    case 1n+_ 0n:
      impossible({a == b : Nat}, h)
    case 1n+x 1n+y:
      %nat_eq(x, y, h) : {1n+x == 1n+_ : Nat}
      {==}

def left(+a: Bool, +b: Bool, h: Checked(Bool.and(a, b))) -> Checked(a):
  match a:
    case False{}:
      h
    case True{}:
      Unit{}

def right(+a: Bool, +b: Bool, h: Checked(Bool.and(a, b))) -> Checked(b):
  match a:
    case False{}:
      impossible(Checked(b), h)
    case True{}:
      h

def guarded(-A: Data, -P: A -> Type, +ok: Bool, error: String, -next: Intent.Parse(A), prove: Checked(ok) -> OnDone(A, next, P)) -> OnDone(A, Result.bind(&2, &2, String, Unit, A, Intent.check(ok, error), _ => next), P):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      prove(Unit{})

def check_evidence(+ok: Bool, error: String, -T: Type, prove: Checked(ok) -> T) -> OnDone(Unit, Intent.check(ok, error), _ => T):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      prove(Unit{})

def join_at(+xs: Intent.Octets, +n: Nat) -> {List.append(&2, Nat, List.take(&2, Nat, xs, n), List.drop(&2, Nat, xs, n)) == xs : Intent.Octets}:
  match xs n:
    case Nil{} _:
      {==}
    case Con{_ , _} 0n:
      {==}
    case Con{h, t} 1n+p:
      +tail = List.append(&2, Nat, List.take(&2, Nat, t, p), List.drop(&2, Nat, t, p))
      %join_at(t, p) : {(h <> tail) == (h <> _) : Intent.Octets}
      {==}
