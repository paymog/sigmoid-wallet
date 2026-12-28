import Base
import ./mcp-scope.bend as M
import ./identifier.bend as N

def safe(+p: M.Value, id: M.Value, +grant: M.Names, decision: M.Decision) -> Type:
  match decision:
    case M.Allow{M.Listing{names}}: {names == grant : M.Names}
    case M.Allow{M.Account{+profile, _}}:
      {M.member(profile, grant) == True{} : Bool} & {M.Str{profile} == p : M.Value}
    case M.Allow{M.Payment{+profile, plan}}:
      {M.member(profile, grant) == True{} : Bool} & {M.Str{profile} == p : M.Value} & {M.Str{plan} == id : M.Value}
    case _: Unit

# A second profile key cannot override the first, or substitute for a plan.
law sound:
  for name: M.Value
  for +args: M.Value
  for +grant: M.Names
  safe(M.field(args, "profile"), M.field(args, "plan"), grant, M.call(name, args, grant))

def one(p: String) -> M.Value: M.Obj{[M.Field{"profile", M.Str{p}}]}
def two(p: String, id: String) -> M.Value: M.Obj{[M.Field{"profile", M.Str{p}}, M.Field{"plan", M.Str{id}}]}
def swapped(p: String, id: String) -> M.Value: M.Obj{[M.Field{"plan", M.Str{id}}, M.Field{"profile", M.Str{p}}]}

law listing:
  for +grant: M.Names
  {M.call(M.Str{"profiles"}, M.Obj{[]}, grant) == M.Allow{M.Listing{grant}} : M.Decision} &
  {M.call(M.Str{"profiles"}, M.Absent{}, grant) == M.Allow{M.Listing{grant}} : M.Decision}

law complete:
  for +p: String
  for +grant: M.Names
  for valid: {N.public(p, 32n) == True{} : Bool}
  for granted: {M.member(p, grant) == True{} : Bool}
  {M.call(M.Str{"balance"}, one(p), grant) == M.Allow{M.Account{p, M.Funds{}}} : M.Decision} &
  {M.call(M.Str{"history"}, one(p), grant) == M.Allow{M.Account{p, M.Activity{}}} : M.Decision} &
  {M.call(M.Str{"addresses"}, one(p), grant) == M.Allow{M.Account{p, M.Receive{}}} : M.Decision}

# Object order is immaterial, but a missing plan never identifies a payment.
law payment:
  for +p: String
  for +id: String
  for +grant: M.Names
  for valid: {N.public(p, 32n) == True{} : Bool}
  for plan: {N.public(id, 64n) == True{} : Bool}
  for granted: {M.member(p, grant) == True{} : Bool}
  {M.call(M.Str{"status"}, two(p, id), grant) == M.Allow{M.Payment{p, id}} : M.Decision} &
  {M.call(M.Str{"status"}, swapped(p, id), grant) == M.Allow{M.Payment{p, id}} : M.Decision}

law indistinguishable:
  for +name: M.Value
  for +a: M.Value
  for +b: M.Value
  for +p: String
  for +q: String
  for +grant: M.Names
  for left: {M.field(a, "profile") == M.Str{p} : M.Value}
  for right: {M.field(b, "profile") == M.Str{q} : M.Value}
  for shape: {M.args(a) == M.args(b) : M.Shape}
  for same: {M.field(a, "plan") == M.field(b, "plan") : M.Value}
  for valid: {N.public(p, 32n) == True{} : Bool}
  for other: {N.public(q, 32n) == True{} : Bool}
  for denied: {M.member(p, grant) == False{} : Bool}
  for outside: {M.member(q, grant) == False{} : Bool}
  {M.call(name, a, grant) == M.call(name, b, grant) : M.Decision}

# A split can fall inside a UTF-8 sequence or an overlong line, even just before LF.
law split:
  for +a: String
  for +b: String
  for +state: M.Stream
  {M.feed(a ++ b, state) == M.feed(b, M.feed(a, state)) : M.Stream}

def no_lf(s: String) -> Type:
  match s:
    case SNil{}: Unit
    case SCon{c, t}: {M.lf(c) == False{} : Bool} & no_lf(t)

# The first byte past capacity must invalidate the whole line, not leave its prefix.
law frame:
  for +line: String
  for +limit: Nat
  for clean: no_lf(line)
  {M.feed(line ++ "\n", M.Stream{limit, "", []}) == M.Stream{M.limit(), "", [Bool.pick(String, Nat.is_le(String.length(line), limit), line, "")]} : M.Stream}

def bound(p: M.Value, grant: M.Names, who: M.Access) -> Type:
  match who:
    case M.Granted{+name}: {M.member(name, grant) == True{} : Bool} & {M.Str{name} == p : M.Value}
    case M.Denied{}: Unit
    case M.Malformed{}: Unit

def resolved(valid: Bool, +ok: Bool, +p: String, +grant: M.Names, h: {M.member(p, grant) == ok : Bool}) ->
    bound(M.Str{p}, grant, M.access(valid, ok, p)):
  match valid ok:
    case True{} True{}: (h, {==})
    case True{} False{}: Unit{}
    case False{} _: Unit{}

def scoped(+p: M.Value, +grant: M.Names) -> bound(p, grant, M.scope(p, grant)):
  match p:
    case M.Str{+name}: resolved(N.public(name, 32n), M.member(name, grant), name, grant, {==})
    case M.Num{_}: Unit{}
    case M.Obj{_}: Unit{}
    case M.Field{_, _}: Unit{}
    case M.Other{}: Unit{}
    case M.Absent{}: Unit{}

def account(+who: M.Access, read: M.Read, +p: M.Value, id: M.Value, +grant: M.Names, h: bound(p, grant, who)) ->
    safe(p, id, grant, M.account(who, read)):
  match who:
    case M.Granted{_}: h
    case M.Denied{}: Unit{}
    case M.Malformed{}: Unit{}

def pay(+valid: Bool, +who: M.Access, +p: M.Value, +id: String, +grant: M.Names, h: bound(p, grant, who)) ->
    safe(p, M.Str{id}, grant, Bool.pick(M.Decision, valid, M.payment(who, id), M.Invalid{})):
  match valid who:
    case False{} _: Unit{}
    case True{} M.Granted{_}:
      (a, b) = h
      (a, b, {==})
    case True{} M.Denied{}: Unit{}
    case True{} M.Malformed{}: Unit{}

def dispatch(tool: M.ReadTool, shape: M.Shape, +id: M.Value, +who: M.Access, +p: M.Value, +grant: M.Names, h: bound(p, grant, who)) ->
    safe(p, id, grant, M.dispatch(tool, shape, id, who, grant)):
  match tool shape id:
    case M.Profiles{} M.Empty{} _: {==}
    case M.Profiles{} M.Single{} _: Unit{}
    case M.Profiles{} M.Pair{} _: Unit{}
    case M.Profiles{} M.Extra{} _: Unit{}
    case M.Snapshot{read} M.Single{} _: account(who, read, p, id, grant, h)
    case M.Snapshot{_} M.Empty{} _: Unit{}
    case M.Snapshot{_} M.Pair{} _: Unit{}
    case M.Snapshot{_} M.Extra{} _: Unit{}
    case M.Status{} M.Empty{} _: Unit{}
    case M.Status{} M.Single{} _: Unit{}
    case M.Status{} M.Extra{} _: Unit{}
    case M.Status{} M.Pair{} M.Str{+plan}: pay(N.public(plan, 64n), who, p, plan, grant, h)
    case M.Status{} M.Pair{} M.Num{_}: Unit{}
    case M.Status{} M.Pair{} M.Obj{_}: Unit{}
    case M.Status{} M.Pair{} M.Field{_, _}: Unit{}
    case M.Status{} M.Pair{} M.Other{}: Unit{}
    case M.Status{} M.Pair{} M.Absent{}: Unit{}
    case M.Unknown{} _ _: Unit{}

def sound(name, args, grant):
  dispatch(M.known(name), M.args(args), M.field(args, "plan"), M.scope(M.field(args, "profile"), grant),
    M.field(args, "profile"), grant, scoped(M.field(args, "profile"), grant))

def listing(grant):
  ({==}, {==})

def access(+p: String, +valid: Bool, +allowed: Bool, v: {valid == True{} : Bool}, a: {allowed == True{} : Bool}) ->
    {M.access(valid, allowed, p) == M.Granted{p} : M.Access}:
  %Equal.sym(Bool, valid, True{}, v) : {M.access(_, allowed, p) == M.Granted{p} : M.Access}
  %Equal.sym(Bool, allowed, True{}, a) : {M.access(True{}, _, p) == M.Granted{p} : M.Access}
  {==}

def complete(p, grant, valid, granted):
  +h = access(p, N.public(p, 32n), M.member(p, grant), valid, granted)
  (Equal.cong(M.Access, M.Decision, x => M.account(x, M.Funds{}), M.scope(M.Str{p}, grant), M.Granted{p}, h),
   Equal.cong(M.Access, M.Decision, x => M.account(x, M.Activity{}), M.scope(M.Str{p}, grant), M.Granted{p}, h),
   Equal.cong(M.Access, M.Decision, x => M.account(x, M.Receive{}), M.scope(M.Str{p}, grant), M.Granted{p}, h))

def paid(+p: String, +id: String, +who: M.Access, h: {who == M.Granted{p} : M.Access}, valid: {N.public(id, 64n) == True{} : Bool}) ->
    {Bool.pick(M.Decision, N.public(id, 64n), M.payment(who, id), M.Invalid{}) == M.Allow{M.Payment{p, id}} : M.Decision}:
  %Equal.sym(Bool, N.public(id, 64n), True{}, valid) :
    {Bool.pick(M.Decision, _, M.payment(who, id), M.Invalid{}) == M.Allow{M.Payment{p, id}} : M.Decision}
  Equal.cong(M.Access, M.Decision, x => M.payment(x, id), who, M.Granted{p}, h)

def payment(p, id, grant, valid, plan, granted):
  +h = paid(p, id, M.scope(M.Str{p}, grant), access(p, N.public(p, 32n), M.member(p, grant), valid, granted), plan)
  (h, h)

def denied(+v: M.Value, +p: String, +grant: M.Names, h: {v == M.Str{p} : M.Value},
    valid: {N.public(p, 32n) == True{} : Bool}, outside: {M.member(p, grant) == False{} : Bool}) ->
    {M.scope(v, grant) == M.Denied{} : M.Access}:
  %Equal.sym(M.Value, v, M.Str{p}, h) : {M.scope(_, grant) == M.Denied{} : M.Access}
  %Equal.sym(Bool, N.public(p, 32n), True{}, valid) : {M.access(_, M.member(p, grant), p) == M.Denied{} : M.Access}
  %Equal.sym(Bool, M.member(p, grant), False{}, outside) : {M.access(True{}, _, p) == M.Denied{} : M.Access}
  {==}

def indistinguishable(name, a, b, p, q, grant, left, right, shape, same, valid, other, denied_p, outside):
  +tool = M.known(name)
  +x = M.field(a, "plan")
  +y = M.field(b, "plan")
  +u = M.scope(M.field(a, "profile"), grant)
  +v = M.scope(M.field(b, "profile"), grant)
  %shape : {M.call(name, a, grant) == M.dispatch(tool, _, y, v, grant) : M.Decision}
  %same : {M.call(name, a, grant) == M.dispatch(tool, M.args(a), _, v, grant) : M.Decision}
  %Equal.sym(M.Access, u, M.Denied{}, denied(M.field(a, "profile"), p, grant, left, valid, denied_p)) :
    {M.dispatch(tool, M.args(a), x, _, grant) == M.dispatch(tool, M.args(a), x, v, grant) : M.Decision}
  %Equal.sym(M.Access, v, M.Denied{}, denied(M.field(b, "profile"), q, grant, right, other, outside)) :
    {M.dispatch(tool, M.args(a), x, M.Denied{}, grant) == M.dispatch(tool, M.args(a), x, _, grant) : M.Decision}
  {==}

def split(a, b, state):
  match a:
    case SNil{}: {==}
    case SCon{c, rest}: split(rest, b, M.step(state, c))

def drain(+line: String, clean: no_lf(line)) ->
    {M.feed(line ++ "\n", M.Stream{0n, "", []}) == M.Stream{M.limit(), "", [""]} : M.Stream}:
  match line:
    case SNil{}: {==}
    case SCon{+c, +rest}:
      (head, tail) = clean
      %Equal.sym(Bool, M.lf(c), False{}, head) :
        {M.feed(rest ++ "\n", M.advance(_, c, M.Stream{0n, "", []})) == M.Stream{M.limit(), "", [""]} : M.Stream}
      drain(rest, tail)

def into(+line: String, +limit: Nat, +rev: String, clean: no_lf(line)) ->
    {M.feed(line ++ "\n", M.Stream{limit, rev, []}) == M.Stream{M.limit(), "", [Bool.pick(String, Nat.is_le(String.length(line), limit), M.reverse(rev, line), "")]} : M.Stream}:
  match line limit:
    case SNil{} 0n: {==}
    case SNil{} 1n+k: {==}
    case SCon{+c, +rest} 0n:
      (head, tail) = clean
      %Equal.sym(Bool, M.lf(c), False{}, head) :
        {M.feed(rest ++ "\n", M.advance(_, c, M.Stream{0n, rev, []})) == M.Stream{M.limit(), "", [""]} : M.Stream}
      drain(rest, tail)
    case SCon{+c, +rest} 1n++k:
      (head, tail) = clean
      %Equal.sym(Bool, M.lf(c), False{}, head) :
        {M.feed(rest ++ "\n", M.advance(_, c, M.Stream{1n+k, rev, []})) == M.Stream{M.limit(), "", [Bool.pick(String, Nat.is_le(String.length(rest), k), M.reverse(rev, SCon{c, rest}), "")]} : M.Stream}
      into(rest, k, SCon{c, rev}, tail)

def frame(line, limit, clean):
  into(line, limit, "", clean)
