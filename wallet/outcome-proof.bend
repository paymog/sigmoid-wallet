import Base
import ./settlement.bend as O

type Sibling is Data:
  Other{item: O.Decision, name: String, kind: String}

def siblings(xs: List<&2, Sibling>, group: O.Group) -> O.Group:
  match xs:
    case Nil{}: group
    case Con{Other{item, name, kind}, rest}:
      siblings(rest, O.add(item, False{}, name, kind, group))

def target(group: O.Group) -> O.Decision:
  O.Group{main, _} = group
  main

def preserve(xs: List<&2, Sibling>, +group: O.Group) ->
    {target(siblings(xs, group)) == target(group) : O.Decision}:
  match xs group:
    case Nil{} _: {==}
    case Con{Other{Fail{_}, _, _}, rest} acc: preserve(rest, acc)
    case Con{Other{Done{O.Row{v, _, _, _}}, name, kind}, rest} O.Group{main, related}:
      preserve(rest, O.Group{main, O.Related{name, kind, v} <> related})

law isolated:
  for before: List<&2, Sibling>
  for after: List<&2, Sibling>
  for +item: O.Decision
  for name: String
  for kind: String
  for initial: O.Group
  {target(siblings(after, O.add(item, True{}, name, kind, siblings(before, initial)))) == item : O.Decision}

def set(+item: O.Decision, name: String, kind: String, group: O.Group, after: List<&2, Sibling>) ->
    {target(siblings(after, O.add(item, True{}, name, kind, group))) == item : O.Decision}:
  match item group:
    case Fail{error} O.Group{_, r}: preserve(after, O.Group{Fail{error}, r})
    case Done{O.Row{v, d, t, a}} O.Group{_, r}: preserve(after, O.Group{Done{O.Row{v, d, t, a}}, r})

def isolated(before, after, item, name, kind, initial):
  set(item, name, kind, siblings(before, initial), after)
