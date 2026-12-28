import Base
import ./connect-reply.bend as R

# A:7 and B:7 collide without the topic. A choice before admission cannot reserve 7.
# Refusing after an unknown send cannot replace it. A confirmed send ends retries.
law history:
  for +topic: String
  for +id: String
  for +end: U32
  for +until: U32
  for +past: Events
  for +now: U32
  {R.wire(topic,run(topic,id,end,until,past,R.Absent{}),end,until,now) ==
    specification(topic,end,until,select(topic,id,past),now) : R.Output}

def Events() -> Data: List<&2,R.ReplyEvent>
def Actions() -> Data: List<&2,R.Action>

def run(+t: String,+i: String,+x: U32,+u: U32,past: Events,s: R.State) -> R.State:
  match past:
    case []: s
    case e <> rest: run(t,i,x,u,rest,R.step(t,i,x,u,s,e))

# Read the history in order. Keep only this request and interruptions that affect it.
def relevant(t: String,i: String,v: String,j: String,a: R.Action) -> Bool:
  match a:
    case R.Clock{_}: True{}
    case R.Disconnect{}: String.eq(t,v)
    case R.Revoke{}: String.eq(t,v)
    case _: String.eq(t,v) && String.eq(i,j)

def select(+t: String,+i: String,past: Events) -> Actions:
  match past:
    case []: []
    case R.ReplyEvent{v,j,+a} <> rest:
      +xs = select(t,i,rest)
      Bool.pick(Actions,relevant(t,i,v,j,a),a <> xs,xs)

# Clock readings and session endings anywhere in the list can disqualify a reply.
def live(+x: U32,+u: U32,xs: Actions,+n: U32) -> Bool:
  match xs:
    case []: U32.is_lt(n,x) && U32.is_lt(n,u)
    case R.Revoke{} <> _: False{}
    case R.Disconnect{} <> _: False{}
    case R.Clock{+k} <> rest: (U32.is_lt(k,x) && U32.is_lt(k,u)) && live(x,u,rest,n)
    case _ <> rest: live(x,u,rest,n)

def after_admit(xs: Actions) -> Actions:
  match xs:
    case []: []
    case R.Admit{} <> rest: rest
    case _ <> rest: after_admit(rest)

type Selection is Data:
  Unchosen{}
  Chosen{message: String,remaining: Actions}

def first_choice(xs: Actions) -> Selection:
  match xs:
    case []: Unchosen{}
    case R.Answer{m} <> rest: Chosen{m,rest}
    case R.Refuse{m} <> rest: Chosen{m,rest}
    case _ <> rest: first_choice(rest)

# A confirmation before the first choice cannot acknowledge that choice.
def confirmed(xs: Actions) -> Bool:
  match xs:
    case []: False{}
    case R.Attempt{True{}} <> _: True{}
    case _ <> rest: confirmed(rest)

def outstanding(t: String,c: Selection) -> R.Output:
  match c:
    case Unchosen{}: R.Quiet{}
    case Chosen{m,rest}: Bool.pick(R.Output,confirmed(rest),R.Quiet{},R.Publish{t,m})

def allowed(ok: Bool,out: R.Output) -> R.Output:
  Bool.pick(R.Output,ok,out,R.Quiet{})

def specification(t: String,x: U32,u: U32,+xs: Actions,n: U32) -> R.Output:
  allowed(live(x,u,xs,n),outstanding(t,first_choice(after_admit(xs))))

def expect(t: String,x: U32,u: U32,+xs: Actions,n: U32,s: R.State) -> R.Output:
  match s:
    case R.Absent{}: specification(t,x,u,xs,n)
    case R.Admitted{}: allowed(live(x,u,xs,n),outstanding(t,first_choice(xs)))
    case R.Fixed{m}: allowed(live(x,u,xs,n),outstanding(t,Chosen{m,xs}))
    case R.Closed{}: R.Quiet{}

def silence(+b: Bool) -> {R.Quiet{} == allowed(b,R.Quiet{}) : R.Output}:
  match b:
    case True{}: {==}
    case False{}: {==}

def combine(+a: Bool,+b: Bool,+out: R.Output) ->
    {allowed(a,allowed(b,out)) == allowed(a && b,out) : R.Output}:
  match a:
    case True{}: {==}
    case False{}: {==}

def clock(+t: String,+x: U32,+u: U32,+xs: Actions,+n: U32,+s: R.State,+ok: Bool) ->
    {expect(t,x,u,xs,n,Bool.pick(R.State,ok,s,R.Closed{})) == Bool.pick(R.Output,ok,expect(t,x,u,xs,n,s),R.Quiet{}) : R.Output}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def closed(+t: String,+x: U32,+u: U32,+xs: Actions,+n: U32,+ok: Bool) ->
    {expect(t,x,u,xs,n,Bool.pick(R.State,ok,R.Closed{},R.Closed{})) == R.Quiet{} : R.Output}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def tick(+t: String,+x: U32,+u: U32,+xs: Actions,+n: U32,+s: R.State,+k: U32) ->
    {expect(t,x,u,xs,n,R.advance(s,R.Clock{k},x,u)) == expect(t,x,u,R.Clock{k} <> xs,n,s) : R.Output}:
  match s:
    case R.Absent{}:
      +ok = U32.is_lt(k,x) && U32.is_lt(k,u)
      +out = outstanding(t,first_choice(after_admit(xs)))
      Equal.trans(R.Output,expect(t,x,u,xs,n,R.advance(R.Absent{},R.Clock{k},x,u)),allowed(ok,allowed(live(x,u,xs,n),out)),allowed(ok && live(x,u,xs,n),out),
        clock(t,x,u,xs,n,R.Absent{},ok),combine(ok,live(x,u,xs,n),out))
    case R.Admitted{}:
      +ok = U32.is_lt(k,x) && U32.is_lt(k,u)
      +out = outstanding(t,first_choice(xs))
      Equal.trans(R.Output,expect(t,x,u,xs,n,R.advance(R.Admitted{},R.Clock{k},x,u)),allowed(ok,allowed(live(x,u,xs,n),out)),allowed(ok && live(x,u,xs,n),out),
        clock(t,x,u,xs,n,R.Admitted{},ok),combine(ok,live(x,u,xs,n),out))
    case R.Fixed{m}:
      +ok = U32.is_lt(k,x) && U32.is_lt(k,u)
      +out = outstanding(t,Chosen{m,xs})
      Equal.trans(R.Output,expect(t,x,u,xs,n,R.advance(R.Fixed{m},R.Clock{k},x,u)),allowed(ok,allowed(live(x,u,xs,n),out)),allowed(ok && live(x,u,xs,n),out),
        clock(t,x,u,xs,n,R.Fixed{m},ok),combine(ok,live(x,u,xs,n),out))
    case R.Closed{}: closed(t,x,u,xs,n,U32.is_lt(k,x) && U32.is_lt(k,u))

def local(+t: String,+x: U32,+u: U32,+xs: Actions,+n: U32,+s: R.State,+a: R.Action) ->
    {expect(t,x,u,xs,n,R.advance(s,a,x,u)) == expect(t,x,u,a <> xs,n,s) : R.Output}:
  match s a:
    case R.Absent{} R.Clock{k}: tick(t,x,u,xs,n,R.Absent{},k)
    case R.Absent{} R.Admit{}: {==}
    case R.Absent{} R.Answer{_}: {==}
    case R.Absent{} R.Refuse{_}: {==}
    case R.Absent{} R.Attempt{True{}}: {==}
    case R.Absent{} R.Attempt{False{}}: {==}
    case R.Absent{} R.Revoke{}: {==}
    case R.Absent{} R.Disconnect{}: {==}
    case R.Admitted{} R.Clock{k}: tick(t,x,u,xs,n,R.Admitted{},k)
    case R.Admitted{} R.Admit{}: {==}
    case R.Admitted{} R.Answer{_}: {==}
    case R.Admitted{} R.Refuse{_}: {==}
    case R.Admitted{} R.Attempt{True{}}: {==}
    case R.Admitted{} R.Attempt{False{}}: {==}
    case R.Admitted{} R.Revoke{}: {==}
    case R.Admitted{} R.Disconnect{}: {==}
    case R.Fixed{m} R.Clock{k}: tick(t,x,u,xs,n,R.Fixed{m},k)
    case R.Fixed{m} R.Admit{}: {==}
    case R.Fixed{m} R.Answer{_}: {==}
    case R.Fixed{m} R.Refuse{_}: {==}
    case R.Fixed{m} R.Attempt{True{}}: silence(live(x,u,xs,n))
    case R.Fixed{m} R.Attempt{False{}}: {==}
    case R.Fixed{m} R.Revoke{}: {==}
    case R.Fixed{m} R.Disconnect{}: {==}
    case R.Closed{} R.Clock{k}: tick(t,x,u,xs,n,R.Closed{},k)
    case R.Closed{} R.Admit{}: {==}
    case R.Closed{} R.Answer{_}: {==}
    case R.Closed{} R.Refuse{_}: {==}
    case R.Closed{} R.Attempt{True{}}: {==}
    case R.Closed{} R.Attempt{False{}}: {==}
    case R.Closed{} R.Revoke{}: {==}
    case R.Closed{} R.Disconnect{}: {==}

def scoped(+t: String,+x: U32,+u: U32,+xs: Actions,+n: U32,+s: R.State,+a: R.Action,+b: Bool) ->
    {expect(t,x,u,xs,n,Bool.pick(R.State,b,R.advance(s,a,x,u),s)) == expect(t,x,u,Bool.pick(Actions,b,a <> xs,xs),n,s) : R.Output}:
  match b:
    case True{}: local(t,x,u,xs,n,s,a)
    case False{}: {==}

def event(+t: String,+i: String,+x: U32,+u: U32,+past: Events,+n: U32,+s: R.State,+e: R.ReplyEvent) ->
    {expect(t,x,u,select(t,i,past),n,R.step(t,i,x,u,s,e)) == expect(t,x,u,select(t,i,e <> past),n,s) : R.Output}:
  match e:
    case R.ReplyEvent{+v,+j,R.Admit{}}: scoped(t,x,u,select(t,i,past),n,s,R.Admit{},relevant(t,i,v,j,R.Admit{}))
    case R.ReplyEvent{+v,+j,R.Answer{m}}: scoped(t,x,u,select(t,i,past),n,s,R.Answer{m},relevant(t,i,v,j,R.Answer{m}))
    case R.ReplyEvent{+v,+j,R.Refuse{m}}: scoped(t,x,u,select(t,i,past),n,s,R.Refuse{m},relevant(t,i,v,j,R.Refuse{m}))
    case R.ReplyEvent{+v,+j,R.Attempt{ok}}: scoped(t,x,u,select(t,i,past),n,s,R.Attempt{ok},relevant(t,i,v,j,R.Attempt{ok}))
    case R.ReplyEvent{+v,+j,R.Disconnect{}}: scoped(t,x,u,select(t,i,past),n,s,R.Disconnect{},relevant(t,i,v,j,R.Disconnect{}))
    case R.ReplyEvent{+v,+j,R.Revoke{}}: scoped(t,x,u,select(t,i,past),n,s,R.Revoke{},relevant(t,i,v,j,R.Revoke{}))
    case R.ReplyEvent{+v,+j,R.Clock{k}}: scoped(t,x,u,select(t,i,past),n,s,R.Clock{k},relevant(t,i,v,j,R.Clock{k}))

def last(+t: String,+x: U32,+u: U32,+n: U32,+s: R.State,+b: Bool,h: {b == (U32.is_lt(n,x) && U32.is_lt(n,u)) : Bool}) ->
    {R.output(t,Bool.pick(R.State,b,s,R.Closed{})) == expect(t,x,u,[],n,s) : R.Output}:
  match s b:
    case R.Fixed{+m} True{}:
      %h : {R.Publish{t,m} == Bool.pick(R.Output,_,R.Publish{t,m},R.Quiet{}) : R.Output}
      {==}
    case R.Fixed{+m} False{}:
      %h : {R.Quiet{} == Bool.pick(R.Output,_,R.Publish{t,m},R.Quiet{}) : R.Output}
      {==}
    case R.Absent{} True{}: silence(U32.is_lt(n,x) && U32.is_lt(n,u))
    case R.Absent{} False{}: silence(U32.is_lt(n,x) && U32.is_lt(n,u))
    case R.Admitted{} True{}: silence(U32.is_lt(n,x) && U32.is_lt(n,u))
    case R.Admitted{} False{}: silence(U32.is_lt(n,x) && U32.is_lt(n,u))
    case R.Closed{} True{}: {==}
    case R.Closed{} False{}: {==}

def trace(+t: String,+i: String,+x: U32,+u: U32,+past: Events,+n: U32,+s: R.State) ->
    {R.wire(t,run(t,i,x,u,past,s),x,u,n) == expect(t,x,u,select(t,i,past),n,s) : R.Output}:
  match past:
    case []:
      match s:
        case R.Absent{}: last(t,x,u,n,R.Absent{},U32.is_lt(n,x) && U32.is_lt(n,u),{==})
        case R.Admitted{}: last(t,x,u,n,R.Admitted{},U32.is_lt(n,x) && U32.is_lt(n,u),{==})
        case R.Fixed{m}: last(t,x,u,n,R.Fixed{m},U32.is_lt(n,x) && U32.is_lt(n,u),{==})
        case R.Closed{}: last(t,x,u,n,R.Closed{},U32.is_lt(n,x) && U32.is_lt(n,u),{==})
    case +e <> +rest:
      +next = R.step(t,i,x,u,s,e)
      Equal.trans(R.Output,R.wire(t,run(t,i,x,u,rest,next),x,u,n),expect(t,x,u,select(t,i,rest),n,next),expect(t,x,u,select(t,i,e <> rest),n,s),trace(t,i,x,u,rest,n,next),event(t,i,x,u,rest,n,s,e))

def history(topic,id,end,until,past,now):
  trace(topic,id,end,until,past,now,R.Absent{})
