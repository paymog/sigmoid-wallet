import Base
import ./connect.bend as C
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B

# Earlier events are newest first. A refused copy doesn't spend the ID; a tick at
# expiry followed by a rollback still ends the session. Saved IDs predate the trace.
law history:
  for +g: C.Grant
  for +past: Events
  for +saved: C.Names
  for +now: U32
  for +until: U32
  for +id: String
  for +chain: String
  for +account: String
  for +method: String
  {accepted(C.step(g,run(g,past,saved),C.Request{now,until,id,chain,account,method})) ==
    (qualifies(g,past,now,until,chain,account,method) && Bool.not(previous(g,past,saved,id))) : Bool}

# Joined accounts alone are ambiguous ("a:b", "c") vs ("a", "b:c"); check chains too.
law agreement:
  for +g: C.Grant
  for +now: U32
  for +until: U32
  for +id: String
  for +chain: String
  for +account: String
  for +method: String
  {accepted(C.step(g,C.State{False{},[]},C.Request{now,until,id,chain,account,method})) ==
    (before(g,now) && (U32.is_lt(now,until) && covers(C.namespace(g),chain,account,method))) : Bool}

def Events() -> Data:
  List<&2,C.Action>

def accepted(d: C.Decision) -> Bool:
  C.Decision{a,_} = d
  a

def after(d: C.Decision) -> C.State:
  C.Decision{_,s} = d
  s

def run(+g: C.Grant,past: Events,saved: C.Names) -> C.State:
  match past:
    case []: C.State{False{},saved}
    case e <> t: after(C.step(g,run(g,t,saved),e))

def stopped(+expiry: U32,past: Events) -> Bool:
  match past:
    case []: False{}
    case C.Revoke{} <> _: True{}
    case C.Tick{now} <> t: stopped(expiry,t) || U32.is_le(expiry,now)
    case C.Request{now,_,_,_,_,_} <> t: stopped(expiry,t) || U32.is_le(expiry,now)

def permits(m: C.Methods,+v: String) -> Bool:
  match m:
    case C.Send{}: String.eq(v,"eth_sendTransaction")
    case C.Typed{}: String.eq(v,"eth_signTypedData_v4")
    case C.Both{}: String.eq(v,"eth_sendTransaction") || String.eq(v,"eth_signTypedData_v4")

def qualifies(g: C.Grant,past: Events,+now: U32,until: U32,c: String,a: String,v: String) -> Bool:
  C.Grant{n,p,m,+x} = g
  Bool.not(stopped(x,past) || U32.is_le(x,now)) && (U32.is_lt(now,until) && String.eq(c,n) && String.eq(a,p) && permits(m,v))

def previous(+g: C.Grant,past: Events,saved: C.Names,+id: String) -> Bool:
  match past:
    case []: C.member(id,saved)
    case C.Request{now,until,k,c,a,v} <> +t:
      (qualifies(g,t,now,until,c,a,v) && String.eq(id,k)) || previous(g,t,saved,id)
    case _ <> t: previous(g,t,saved,id)

def before(g: C.Grant,now: U32) -> Bool:
  C.Grant{_,_,_,x} = g
  Bool.not(U32.is_le(x,now))

def covers(ns: C.Namespace,+chain: String,account: String,method: String) -> Bool:
  C.Namespace{cs,as,ms,_} = ns
  C.member(chain,cs) && C.member(chain ++ ":" ++ account,as) && C.member(method,ms)

def permitted(+m: C.Methods,+v: String) -> {C.member(v,C.methods(m)) == permits(m,v) : Bool}:
  match m:
    case C.Send{}: B.or_false(String.eq(v,"eth_sendTransaction"))
    case C.Typed{}: B.or_false(String.eq(v,"eth_signTypedData_v4"))
    case C.Both{}:
      %B.or_false(String.eq(v,"eth_signTypedData_v4")) : {C.member(v,C.methods(C.Both{})) == (String.eq(v,"eth_sendTransaction") || _) : Bool}
      {==}

def closed(s: C.State) -> Bool:
  C.State{d,_} = s
  d

def used(s: C.State,id: String) -> Bool:
  C.State{_,ids} = s
  C.member(id,ids)

def ends(+d: Bool,+b: Bool,+fresh: Bool,+id: String,+ids: C.Names) ->
    {closed(after(C.admit(Bool.not(d) && b && fresh,d,id,ids))) == d : Bool}:
  match d b fresh:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} _: {==}

def record(+ok: Bool,+d: Bool,+key: String,+ids: C.Names,+id: String,+same: Bool,+old: Bool,
    h: {String.eq(id,key) == same : Bool},k: {C.member(key,ids) == old : Bool}) ->
    {used(after(C.admit(ok && Bool.not(old),d,key,ids)),id) == ((ok && same) || C.member(id,ids)) : Bool}:
  match ok same old:
    case False{} _ _: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}:
      %Equal.sym(Bool,String.eq(id,key),False{},h) : {(_ || C.member(id,ids)) == C.member(id,ids) : Bool}
      {==}
    case True{} True{} False{}:
      %Equal.sym(Bool,String.eq(id,key),True{},h) : {(_ || C.member(id,ids)) == True{} : Bool}
      {==}
    case True{} True{} True{}:
      %Equal.sym(String,id,key,S.eq_of_eq_true(id,key,h)) : {C.member(_,ids) == True{} : Bool}
      k

def recorded(+ok: Bool,+d: Bool,+key: String,+ids: C.Names,+id: String) ->
    {used(after(C.admit(ok && Bool.not(C.member(key,ids)),d,key,ids)),id) == ((ok && String.eq(id,key)) || C.member(id,ids)) : Bool}:
  record(ok,d,key,ids,id,String.eq(id,key),C.member(key,ids),{==},{==})

def live_step(+s: C.State,+n: String,+p: String,+m: C.Methods,+x: U32,+e: C.Action,+past: Events,h: {closed(s) == stopped(x,past) : Bool}) ->
    {closed(after(C.step(C.Grant{n,p,m,x},s,e))) == stopped(x,e <> past) : Bool}:
  match s e:
    case C.State{_,_} C.Revoke{}: {==}
    case C.State{+d,_} C.Tick{+now}:
      Equal.cong(Bool,Bool,v => v || U32.is_le(x,now),d,stopped(x,past),h)
    case C.State{+d,+ids} C.Request{+now,+until,+id,+c,+a,+v}:
      +done = d || U32.is_le(x,now)
      +valid = U32.is_lt(now,until) && String.eq(c,n) && String.eq(a,p) && C.member(v,C.methods(m))
      +fresh = Bool.not(C.member(id,ids))
      %h : {closed(after(C.admit(Bool.not(done) && valid && fresh,done,id,ids))) == (_ || U32.is_le(x,now)) : Bool}
      ends(done,valid,fresh,id,ids)

def life(+n: String,+p: String,+m: C.Methods,+x: U32,+past: Events,+saved: C.Names) ->
    {closed(run(C.Grant{n,p,m,x},past,saved)) == stopped(x,past) : Bool}:
  match past:
    case []: {==}
    case +e <> +t: live_step(run(C.Grant{n,p,m,x},t,saved),n,p,m,x,e,t,life(n,p,m,x,t,saved))

def used_step(+s: C.State,+n: String,+p: String,+m: C.Methods,+x: U32,+e: C.Action,+t: Events,+saved: C.Names,+id: String,
    h: {closed(s) == stopped(x,t) : Bool},old: {used(s,id) == previous(C.Grant{n,p,m,x},t,saved,id) : Bool}) ->
    {used(after(C.step(C.Grant{n,p,m,x},s,e)),id) == previous(C.Grant{n,p,m,x},e <> t,saved,id) : Bool}:
  match s e:
    case C.State{_,_} C.Revoke{}: old
    case C.State{_,_} C.Tick{_}: old
    case C.State{+d,+ids} C.Request{+now,+until,+k,+c,+a,+v}:
      +done = d || U32.is_le(x,now)
      +base = U32.is_lt(now,until) && String.eq(c,n) && String.eq(a,p)
      +ok = Bool.not(done) && (base && C.member(v,C.methods(m)))
      +left = used(after(C.admit(ok && Bool.not(C.member(k,ids)),done,k,ids)),id)
      %old : {left == ((qualifies(C.Grant{n,p,m,x},t,now,until,c,a,v) && String.eq(id,k)) || _) : Bool}
      %h : {left == (((Bool.not(_ || U32.is_le(x,now)) && (base && permits(m,v))) && String.eq(id,k)) || C.member(id,ids)) : Bool}
      %permitted(m,v) : {left == (((Bool.not(done) && (base && _)) && String.eq(id,k)) || C.member(id,ids)) : Bool}
      recorded(ok,done,k,ids,id)

def prior(+n: String,+p: String,+m: C.Methods,+x: U32,+past: Events,+saved: C.Names,+id: String) ->
    {used(run(C.Grant{n,p,m,x},past,saved),id) == previous(C.Grant{n,p,m,x},past,saved,id) : Bool}:
  match past:
    case []: {==}
    case +e <> +t: used_step(run(C.Grant{n,p,m,x},t,saved),n,p,m,x,e,t,saved,id,life(n,p,m,x,t,saved),prior(n,p,m,x,t,saved,id))

def admitted(+ok: Bool,d: Bool,id: String,ids: C.Names) -> {accepted(C.admit(ok,d,id,ids)) == ok : Bool}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def next(+s: C.State,+n: String,+p: String,+m: C.Methods,+x: U32,+t: Events,+saved: C.Names,+now: U32,+until: U32,+id: String,+c: String,+a: String,+v: String,
    h: {closed(s) == stopped(x,t) : Bool},old: {used(s,id) == previous(C.Grant{n,p,m,x},t,saved,id) : Bool}) ->
    {accepted(C.step(C.Grant{n,p,m,x},s,C.Request{now,until,id,c,a,v})) ==
      (qualifies(C.Grant{n,p,m,x},t,now,until,c,a,v) && Bool.not(previous(C.Grant{n,p,m,x},t,saved,id))) : Bool}:
  C.State{+d,+ids} = s
  +done = d || U32.is_le(x,now)
  +base = U32.is_lt(now,until) && String.eq(c,n) && String.eq(a,p)
  +ok = Bool.not(done) && (base && C.member(v,C.methods(m))) && Bool.not(C.member(id,ids))
  +left = accepted(C.admit(ok,done,id,ids))
  %old : {left == (qualifies(C.Grant{n,p,m,x},t,now,until,c,a,v) && Bool.not(_)) : Bool}
  %h : {left == (Bool.not(_ || U32.is_le(x,now)) && (base && permits(m,v)) && Bool.not(C.member(id,ids))) : Bool}
  %permitted(m,v) : {left == (Bool.not(done) && (base && _) && Bool.not(C.member(id,ids))) : Bool}
  admitted(ok,done,id,ids)

def history(g,past,saved,now,until,id,chain,account,method):
  C.Grant{+n,+p,+m,+x} = g
  next(run(C.Grant{n,p,m,x},past,saved),n,p,m,x,past,saved,now,until,id,chain,account,method,life(n,p,m,x,past,saved),prior(n,p,m,x,past,saved,id))

def tail(s: String) -> String:
  match s:
    case SNil{}: ""
    case SCon{_,t}: t

def cancel(+prefix: String,+a: String,+b: String,h: {prefix ++ a == prefix ++ b : String}) -> {a == b : String}:
  match prefix:
    case SNil{}: h
    case SCon{+c,+t}: cancel(t,a,b,Equal.cong(String,String,tail,SCon{c,t ++ a},SCon{c,t ++ b},h))

def eq_true(+a: String,+b: String,h: {a == b : String}) -> {String.eq(a,b) == True{} : Bool}:
  %h : {String.eq(a,_) == True{} : Bool}
  S.eq_refl(a)

def equal_prefix(+s: String,+a: String,+b: String,+u: Bool,+v: Bool,h: {String.eq(s ++ a,s ++ b) == u : Bool},k: {String.eq(a,b) == v : Bool}) -> {u == v : Bool}:
  match u v:
    case True{} True{}: {==}
    case False{} False{}: {==}
    case True{} False{}:
      %k : {True{} == _ : Bool}
      Equal.sym(Bool,String.eq(a,b),True{},eq_true(a,b,cancel(s,a,b,S.eq_of_eq_true(s ++ a,s ++ b,h))))
    case False{} True{}:
      %h : {_ == True{} : Bool}
      eq_true(s ++ a,s ++ b,Equal.cong(String,String,x => s ++ x,a,b,S.eq_of_eq_true(a,b,k)))

def prefix(+s: String,+a: String,+b: String) -> {String.eq(s ++ a,s ++ b) == String.eq(a,b) : Bool}:
  equal_prefix(s,a,b,String.eq(s ++ a,s ++ b),String.eq(a,b),{==},{==})

def joined(+c: String,+n: String,+a: String,+p: String,+same: Bool,h: {String.eq(c,n) == same : Bool}) ->
    {(same && String.eq(a,p)) == (same && String.eq(c ++ ":" ++ a,n ++ ":" ++ p)) : Bool}:
  match same:
    case False{}: {==}
    case True{}:
      %S.eq_of_eq_true(c,n,h) : {String.eq(a,p) == String.eq(c ++ ":" ++ a,_ ++ ":" ++ p) : Bool}
      %prefix(":",a,p) : {_ == String.eq(c ++ ":" ++ a,c ++ ":" ++ p) : Bool}
      Equal.sym(Bool,String.eq(c ++ ":" ++ a,c ++ ":" ++ p),String.eq(":" ++ a,":" ++ p),prefix(c,":" ++ a,":" ++ p))

def matches(+c: String,+n: String,+a: String,+p: String) ->
    {(String.eq(c,n) && String.eq(a,p)) == (C.member(c,[n]) && C.member(c ++ ":" ++ a,[n ++ ":" ++ p])) : Bool}:
  +x = String.eq(c,n)
  +y = String.eq(c ++ ":" ++ a,n ++ ":" ++ p)
  %Equal.sym(Bool,x || False{},x,B.or_false(x)) : {(x && String.eq(a,p)) == (_ && (y || False{})) : Bool}
  %Equal.sym(Bool,y || False{},y,B.or_false(y)) : {(x && String.eq(a,p)) == (x && _) : Bool}
  joined(c,n,a,p,x,{==})

def regroup(+live: Bool,+timely: Bool,+network: Bool,+owner: Bool,+method: Bool) ->
    {(live && (timely && network && owner && method) && True{}) == (live && (timely && (network && owner && method))) : Bool}:
  match live timely network owner:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} False{} _: {==}
    case True{} True{} True{} False{}: {==}
    case True{} True{} True{} True{}: B.and_true(method)

def agreement(g,now,until,id,chain,account,method):
  C.Grant{+n,+p,+m,+x} = g
  +d = U32.is_le(x,now)
  +b = U32.is_lt(now,until)
  +net = String.eq(chain,n)
  +owner = String.eq(account,p)
  +allowed = C.member(method,C.methods(m))
  +ok = Bool.not(d) && (b && net && owner && allowed) && True{}
  %matches(chain,n,account,p) : {accepted(C.admit(ok,d,id,[])) == (Bool.not(d) && (b && (_ && allowed))) : Bool}
  %Equal.sym(Bool,accepted(C.admit(ok,d,id,[])),ok,admitted(ok,d,id,[])) : {_ == (Bool.not(d) && (b && (net && owner && allowed))) : Bool}
  regroup(Bool.not(d),b,net,owner,allowed)
