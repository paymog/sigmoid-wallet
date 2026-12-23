import Base
import ./evm-outcome.bend as O

def Claims() -> Data:
  List<&2, Maybe<&2, O.Receipt>>

def claims(xs: List<&2, O.Seen>) -> Claims:
  match xs:
    case Nil{}: []
    case Con{O.Absent{}, rest}: claims(rest)
    case Con{O.Pending{_}, rest}: claims(rest)
    case Con{O.Invalid{}, rest}: None{} <> claims(rest)
    case Con{O.Mined{r}, rest}: Some{r} <> claims(rest)

def spec(xs: Claims, t: O.Seen, used: Bool) -> O.Outcome:
  match xs t used:
    case Nil{} O.Absent{} False{}: O.Open{True{}}
    case Nil{} O.Pending{_} False{}: O.Open{False{}}
    case Nil{} O.Absent{} True{}: O.Consumed{}
    case Nil{} O.Pending{_} True{}: O.Consumed{}
    case Nil{} O.Mined{r} True{}: O.Own{r}
    case [Some{r}] O.Absent{} True{}: O.Other{r}
    case [Some{r}] O.Pending{_} True{}: O.Other{r}
    case _ _ _: O.Unknown{}

def add(+r: O.Receipt, +xs: Claims, +t: O.Seen, +used: Bool) ->
  {O.rival(r, spec(xs, t, used)) == spec(Some{r} <> xs, t, used) : O.Outcome}:
  match xs t used:
    case Nil{} O.Absent{} True{}: {==}
    case Nil{} O.Absent{} False{}: {==}
    case Nil{} O.Pending{_} True{}: {==}
    case Nil{} O.Pending{_} False{}: {==}
    case Nil{} O.Mined{_} True{}: {==}
    case Nil{} O.Mined{_} False{}: {==}
    case Nil{} O.Invalid{} True{}: {==}
    case Nil{} O.Invalid{} False{}: {==}
    case [Some{_}] O.Absent{} True{}: {==}
    case [Some{_}] O.Absent{} False{}: {==}
    case [Some{_}] O.Pending{_} True{}: {==}
    case [Some{_}] O.Pending{_} False{}: {==}
    case [Some{_}] O.Invalid{} _: {==}
    case [Some{_}] O.Mined{_} _: {==}
    case Con{None{}, _} _ _: {==}
    case Con{Some{_}, Con{_, _}} _ _: {==}

law exact:
  for +xs: List<&2, O.Seen>
  for +t: O.Seen
  for +used: Bool
  {O.decide(t, xs, used) == spec(claims(xs), t, used) : O.Outcome}

def exact(xs, t, used):
  match xs t used:
    case Nil{} O.Absent{} True{}: {==}
    case Nil{} O.Absent{} False{}: {==}
    case Nil{} O.Pending{_} True{}: {==}
    case Nil{} O.Pending{_} False{}: {==}
    case Nil{} O.Mined{_} True{}: {==}
    case Nil{} O.Mined{_} False{}: {==}
    case Nil{} O.Invalid{} True{}: {==}
    case Nil{} O.Invalid{} False{}: {==}
    case Con{O.Absent{}, rest} _ _: exact(rest, t, used)
    case Con{O.Pending{_}, rest} _ _: exact(rest, t, used)
    case Con{O.Invalid{}, _} _ _: {==}
    case Con{O.Mined{+r}, +rest} _ _:
      %add(r, claims(rest), t, used) : {O.rival(r, O.decide(t, rest, used)) == _ : O.Outcome}
      %exact(rest, t, used) : {O.rival(r, O.decide(t, rest, used)) == O.rival(r, _) : O.Outcome}
      {==}

def own(result: O.Outcome) -> Maybe<&2, O.Receipt>:
  match result:
    case O.Own{r}: Some{r}
    case _: None{}

def receipt(t: O.Seen, used: Bool) -> Maybe<&2, O.Receipt>:
  match t used:
    case O.Mined{r} True{}: Some{r}
    case _ _: None{}

def missing(t: O.Seen, used: Bool) -> Bool:
  match t used:
    case O.Absent{} False{}: True{}
    case _ _: False{}

def facts(+result: O.Outcome, +t: O.Seen, +used: Bool, xs: Claims) -> Type:
  match xs:
    case Nil{}:
      {own(result) == receipt(t, used) : Maybe<&2, O.Receipt>} & {O.eligible(result) == missing(t, used) : Bool}
    case Con{_, _}:
      {own(result) == None{} : Maybe<&2, O.Receipt>} & {O.eligible(result) == False{} : Bool}

def blocked(+r: O.Receipt, +rest: O.Outcome) ->
  {own(O.rival(r, rest)) == None{} : Maybe<&2, O.Receipt>} & {O.eligible(O.rival(r, rest)) == False{} : Bool}:
  match rest:
    case O.Open{_}: ({==}, {==})
    case O.Unknown{}: ({==}, {==})
    case O.Consumed{}: ({==}, {==})
    case O.Own{_}: ({==}, {==})
    case O.Other{_}: ({==}, {==})

law own_and_retry:
  for +xs: List<&2, O.Seen>
  for +t: O.Seen
  for +used: Bool
  facts(O.decide(t, xs, used), t, used, claims(xs))

def own_and_retry(xs, t, used):
  match xs t used:
    case Nil{} O.Absent{} True{}: ({==}, {==})
    case Nil{} O.Absent{} False{}: ({==}, {==})
    case Nil{} O.Pending{_} True{}: ({==}, {==})
    case Nil{} O.Pending{_} False{}: ({==}, {==})
    case Nil{} O.Mined{_} True{}: ({==}, {==})
    case Nil{} O.Mined{_} False{}: ({==}, {==})
    case Nil{} O.Invalid{} True{}: ({==}, {==})
    case Nil{} O.Invalid{} False{}: ({==}, {==})
    case Con{O.Absent{}, rest} _ _: own_and_retry(rest, t, used)
    case Con{O.Pending{_}, rest} _ _: own_and_retry(rest, t, used)
    case Con{O.Invalid{}, _} _ _: ({==}, {==})
    case Con{O.Mined{r}, rest} _ _: blocked(r, O.decide(t, rest, used))
