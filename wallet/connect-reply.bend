import Base

type State is Data:
  Absent{}
  Admitted{}
  Fixed{message: String}
  Closed{}

type Action is Data:
  Admit{}
  Answer{message: String}
  Refuse{message: String}
  Attempt{confirmed: Bool}
  Revoke{}
  Disconnect{}
  Clock{now: U32}

type ReplyEvent is Data:
  ReplyEvent{topic: String,id: String,action: Action}

type Output is Data:
  Quiet{}
  Publish{topic: String,message: String}

def advance(+s: State,a: Action,end: U32,until: U32) -> State:
  match s a:
    case _ Revoke{}: Closed{}
    case _ Disconnect{}: Closed{}
    case other Clock{+now}: Bool.pick(State,U32.is_lt(now,end) && U32.is_lt(now,until),other,Closed{})
    case Absent{} Admit{}: Admitted{}
    case Admitted{} Answer{msg}: Fixed{msg}
    case Admitted{} Refuse{msg}: Fixed{msg}
    case Fixed{msg} Attempt{ok}: Bool.pick(State,ok,Closed{},Fixed{msg})
    case other _: other

def applies(topic: String,id: String,t: String,i: String,a: Action) -> Bool:
  match a:
    case Clock{_}: True{}
    case Revoke{}: String.eq(topic,t)
    case Disconnect{}: String.eq(topic,t)
    case _: String.eq(topic,t) && String.eq(id,i)

def step(topic: String,id: String,end: U32,until: U32,+s: State,e: ReplyEvent) -> State:
  ReplyEvent{t,i,+a} = e
  Bool.pick(State,applies(topic,id,t,i,a),advance(s,a,end,until),s)

def output(topic: String,s: State) -> Output:
  match s:
    case Fixed{msg}: Publish{topic,msg}
    case _: Quiet{}

def wire(topic: String,s: State,end: U32,until: U32,now: U32) -> Output:
  output(topic,advance(s,Clock{now},end,until))
