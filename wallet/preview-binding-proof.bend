import Base
import ./preview-binding.bend as P
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B

def bound(result: P.Binding, a: String, b: String, x: String, y: String) -> Type:
  match result:
    case P.Current{_, _, _}: {a == b : String} & {x == y : String}
    case _: Unit

def selected(ok: Bool, +a: String, +b: String, +x: String, +y: String, r: String, t: String, o: P.Observation,
             +e: {String.eq(a,b) && String.eq(x,y) == ok : Bool}) -> bound(P.select(ok,r,t,o),a,b,x,y):
  match ok:
    case False{}: Unit{}
    case True{}:
      (S.eq_of_eq_true(a,b,B.eq_true_of_and_left(String.eq(a,b),String.eq(x,y),e)),
       S.eq_of_eq_true(x,y,B.eq_true_of_and_right(String.eq(a,b),String.eq(x,y),e)))

def current(+a: String, +b: String, +x: String, +y: String, r: String, t: String, p: String, q: String) ->
  bound(P.bind(a,b,x,y,r,t,p,q),a,b,x,y):
  selected(String.eq(a,b) && String.eq(x,y),a,b,x,y,r,t,P.observe(p,q),{==})

def rejected(ok: Bool, +a: String, +b: String, +x: String, +y: String, +r: String, +t: String, +o: P.Observation,
             e: {String.eq(a,b) && String.eq(x,y) == ok : Bool}, different: ({a == b : String} & {x == y : String}) -> Empty) ->
  {P.select(ok,r,t,o) == P.Mismatch{} : P.Binding}:
  match ok:
    case False{}: {==}
    case True{}: Empty.absurd({P.Current{r,t,o} == P.Mismatch{} : P.Binding}, different(selected(True{},a,b,x,y,r,t,o,e)))

def mismatch(+a: String, +b: String, +x: String, +y: String, r: String, t: String, p: String, q: String,
             different: ({a == b : String} & {x == y : String}) -> Empty) ->
  {P.bind(a,b,x,y,r,t,p,q) == P.Mismatch{} : P.Binding}:
  rejected(String.eq(a,b) && String.eq(x,y),a,b,x,y,r,t,P.observe(p,q),{==},different)

def agrees(o: P.Observation, p: String, q: String) -> Type:
  match o:
    case P.Same{}: {p == q : String}
    case _: Unit

def compared(known: Bool, equal: Bool, +p: String, +q: String, e: {String.eq(p,q) == equal : Bool}) ->
  agrees(P.compare(known,equal),p,q):
  match known equal:
    case False{} _: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}: S.eq_of_eq_true(p,q,e)

def observed(result: P.Binding, p: String, q: String) -> Type:
  match result:
    case P.Current{_, _, o}: agrees(o,p,q)
    case _: Unit

def selected_point(ok: Bool, r: String, t: String, +p: String, +q: String) ->
  observed(P.select(ok,r,t,P.observe(p,q)),p,q):
  match ok:
    case False{}: Unit{}
    case True{}: compared(Bool.not(String.is_empty(p) || String.is_empty(q)),String.eq(p,q),p,q,{==})

def same(a: String, b: String, x: String, y: String, r: String, t: String, +p: String, +q: String) ->
  observed(P.bind(a,b,x,y,r,t,p,q),p,q):
  selected_point(String.eq(a,b) && String.eq(x,y),r,t,p,q)
