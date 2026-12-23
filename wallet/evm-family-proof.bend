import Base
import ./evm-family.bend as F

def accepted(d: F.Decision) -> Bool:
  match d:
    case F.Admit{}: True{}
    case F.Refuse{_}: False{}

def eligible(slot: F.Slot, role: F.Role) -> Bool:
  match slot role:
    case F.Free{} F.Original{}: True{}
    case F.Reserved{root} F.SpeedUp{parent}: String.eq(root, parent)
    case F.Reserved{root} F.Cancellation{parent}: String.eq(root, parent)
    case _ _: False{}

def allowed(key: F.Key, slot: F.Slot, c: F.Candidate) -> Bool:
  match key c:
    case F.Nonce{chain, sender, nonce} F.Candidate{F.Nonce{net, address, number}, _, role}:
      (String.eq(chain, net) && (String.eq(sender, address) && String.eq(nonce, number))) && eligible(slot, role)

def link(+ok: Bool) -> {ok == accepted(Bool.pick(F.Decision, ok, F.Admit{}, F.Refuse{"Wrong original plan for this nonce"})) : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def cases(+same: Bool, +slot: F.Slot, +role: F.Role) ->
  {(same && eligible(slot, role)) == accepted(F.decide(same, slot, role)) : Bool}:
  match same slot role:
    case False{} _ _: {==}
    case True{} F.Free{} F.Original{}: {==}
    case True{} F.Free{} F.SpeedUp{_}: {==}
    case True{} F.Free{} F.Cancellation{_}: {==}
    case True{} F.Reserved{_} F.Original{}: {==}
    case True{} F.Reserved{root} F.SpeedUp{parent}: link(String.eq(root, parent))
    case True{} F.Reserved{root} F.Cancellation{parent}: link(String.eq(root, parent))
    case True{} F.Invalid{_} F.Original{}: {==}
    case True{} F.Invalid{_} F.SpeedUp{_}: {==}
    case True{} F.Invalid{_} F.Cancellation{_}: {==}

law exact:
  for +key: F.Key
  for +slot: F.Slot
  for +c: F.Candidate
  {allowed(key, slot, c) == accepted(F.admit(key, slot, c)) : Bool}

def exact(key, slot, c):
  match key c:
    case F.Nonce{chain, sender, nonce} F.Candidate{F.Nonce{net, address, number}, _, role}:
      cases(String.eq(chain, net) && (String.eq(sender, address) && String.eq(nonce, number)), slot, role)

def Requests() -> Data:
  List<&2, F.Candidate>

def next(slot: F.Slot, c: F.Candidate) -> F.Slot:
  match c:
    case F.Candidate{_, id, F.Original{}}: F.Reserved{id}
    case _: slot

def keep(ok: Bool, c: F.Candidate, yes: Requests, no: Requests) -> Requests:
  match ok:
    case True{}: c <> yes
    case False{}: no

def trace(xs: Requests, +key: F.Key, +slot: F.Slot) -> Requests:
  match xs:
    case Nil{}: []
    case Con{+c, +rest}:
      keep(accepted(F.admit(key, slot, c)), c, trace(rest, key, next(slot, c)), trace(rest, key, slot))

def valid(xs: Requests, +key: F.Key, +slot: F.Slot) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{+c, rest}: allowed(key, slot, c) && valid(rest, key, next(slot, c))

def step(+ok: Bool, +key: F.Key, +slot: F.Slot, +c: F.Candidate, +yes: Requests, +no: Requests,
         +h: {allowed(key, slot, c) == ok : Bool}, a: {valid(yes, key, next(slot, c)) == True{} : Bool},
         b: {valid(no, key, slot) == True{} : Bool}) -> {valid(keep(ok, c, yes, no), key, slot) == True{} : Bool}:
  match ok:
    case False{}: b
    case True{}:
      %Equal.sym(Bool, allowed(key, slot, c), True{}, h) : {Bool.and(_, valid(yes, key, next(slot, c))) == True{} : Bool}
      a

law one_family:
  for +xs: Requests
  for +key: F.Key
  for +slot: F.Slot
  {valid(trace(xs, key, slot), key, slot) == True{} : Bool}

def one_family(xs, key, slot):
  match xs:
    case Nil{}: {==}
    case Con{+c, +rest}:
      +after = next(slot, c)
      step(accepted(F.admit(key, slot, c)), key, slot, c, trace(rest, key, after), trace(rest, key, slot),
           exact(key, slot, c), one_family(rest, key, after), one_family(rest, key, slot))
