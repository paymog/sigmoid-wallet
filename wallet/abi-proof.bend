import Base
import ./abi.bend as A
import ../amount-proof.bend as D
import ../amount-math.bend as M
import ../amount.bend as Amount
import ../decoding.bend as Hex
import bend-mathlib@0.8.0.0/nat.bend as N

# The outer option is admission. An admitted non-decimal would be Some{None{}}.
def meaning(r: Maybe<&2, String>) -> Maybe<&2, Maybe<&2, Nat>>:
  match r:
    case None{}: None{}
    case Some{s}: Some{D.value(s)}

def advance(hi: Maybe<&2, Nat>, lo: Maybe<&2, Nat>, acc: Nat, k: Nat -> Maybe<&2, Maybe<&2, Nat>>) -> Maybe<&2, Maybe<&2, Nat>>:
  match hi lo:
    case Some{a} Some{b}: k((256n * acc + (a * 16n + b) : Nat))
    case _ _: None{}

def position(+c: U32, alphabet: String, +start: Nat) -> Maybe<&2, Nat>:
  match alphabet:
    case SNil{}: None{}
    case SCon{Chr{x},rest}:
      Bool.pick(Maybe<&2, Nat>, U32.is_eq(c,x), Some{start}, position(c,rest,1n+start))

def hex(+c: U32) -> Maybe<&2, Nat>:
  lower = Bool.pick(U32,U32.is_le(65,c) && U32.is_le(c,70),U32.add(c,32),c)
  position(lower,"0123456789abcdef",0n)

def offset(d: Maybe<&2, Nat>, start: Nat) -> Maybe<&2, Nat>:
  match d:
    case None{}: None{}
    case Some{n}: Some{Nat.add(start,n)}

def shift(+d: Maybe<&2, Nat>, +start: Nat) -> {offset(A.next(d),start) == offset(d,1n+start) : Maybe<&2, Nat>}:
  match d:
    case None{}: {==}
    case Some{+n}: Equal.cong(Nat,Maybe<&2, Nat>,v => Some{v},Nat.add(start,1n+n),1n+Nat.add(start,n),N.add_succ(start,n))

def positioned(hit: Bool, +d: Maybe<&2, Nat>, +start: Nat, +rest: Maybe<&2, Nat>,
    h: {offset(d,1n+start) == rest : Maybe<&2, Nat>}) ->
    {offset(A.choose(hit,_ => d),start) == Bool.pick(Maybe<&2, Nat>,hit,Some{start},rest) : Maybe<&2, Nat>}:
  match hit:
    case True{}: Equal.cong(Nat,Maybe<&2, Nat>,v => Some{v},Nat.add(start,0n),start,N.add_zero(start))
    case False{}: Equal.trans(Maybe<&2, Nat>,offset(A.next(d),start),offset(d,1n+start),rest,shift(d,start),h)

def index(+c: U32, +s: String, +start: Nat) -> {offset(A.lookup(c,s),start) == position(c,s,start) : Maybe<&2, Nat>}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{x},+rest}: positioned(U32.is_eq(c,x),A.lookup(c,rest),start,position(c,rest,1n+start),index(c,rest,1n+start))

def unshift(+d: Maybe<&2, Nat>) -> {d == offset(d,0n) : Maybe<&2, Nat>}:
  match d:
    case None{}: {==}
    case Some{_}: {==}

def digit_exact(+c: U32) -> {A.digit(c) == hex(c) : Maybe<&2, Nat>}:
  Equal.trans(Maybe<&2, Nat>,A.digit(c),offset(A.digit(c),0n),hex(c),unshift(A.digit(c)),index(Hex.lower(c),"0123456789abcdef",0n))

def scan(n: Nat, s: String, acc: Nat) -> Maybe<&2, Maybe<&2, Nat>>:
  match n s:
    case 0n SNil{}: Some{Some{acc}}
    case 1n+k SCon{Chr{a},SCon{Chr{b},rest}}: advance(hex(a),hex(b),acc,v => scan(k,rest,v))
    case _ _: None{}

def expected(ok: Bool, digits: String) -> Maybe<&2, Maybe<&2, Nat>>:
  match ok:
    case True{}: scan(32n,digits,0n)
    case False{}: None{}

def reference(+s: String) -> Maybe<&2, Maybe<&2, Nat>>:
  expected(String.starts_with(s,"0x"),String.drop(s,2n))

# A short zero and a 33-byte padded zero have the right value but the wrong width.
law reply_exact:
  for +s: String
  {meaning(A.reply(s)) == reference(s) : Maybe<&2, Maybe<&2, Nat>>}

def below(d: Maybe<&2, Nat>, n: Nat) -> Type:
  match d:
    case None{}: Unit
    case Some{x}: N.lt(x,n)

def next(+d: Maybe<&2, Nat>, +n: Nat, h: below(d,n)) -> below(A.next(d),1n+n):
  match d:
    case None{}: Unit{}
    case Some{_}: h

def choose(hit: Bool, +d: Maybe<&2, Nat>, +n: Nat, h: below(d,n)) -> below(A.choose(hit,_ => d),1n+n):
  match hit:
    case True{}: {==}
    case False{}: next(d,n,h)

def lookup(+c: U32, +s: String) -> below(A.lookup(c,s),String.length(s)):
  match s:
    case SNil{}: Unit{}
    case SCon{Chr{x},+t}: choose(U32.is_eq(c,x),A.lookup(c,t),String.length(t),lookup(c,t))

def digit(+c: U32) -> below(A.digit(c),16n):
  lookup(Hex.lower(c),"0123456789abcdef")

def byte(+a: Nat, +b: Nat, ha: N.lt(a,16n), hb: N.lt(b,16n)) -> N.lt(Nat.add(Nat.mul(a,16n),b),256n):
  N.lt_of_le_of_lt(Nat.add(Nat.mul(a,16n),b),Nat.add(240n,b),256n,
    N.add_le_add_right(Nat.mul(a,16n),240n,b,N.mul_le_mul_right(a,15n,16n,N.le_of_lt_succ(a,15n,ha))),
    N.add_lt_add_left(b,16n,240n,hb))

def valid(xs: Maybe<&2, M.Octets>) -> Type:
  match xs:
    case None{}: Unit
    case Some{bs}: M.bounded(bs,256n)

def number(xs: Maybe<&2, M.Octets>, acc: Nat) -> Maybe<&2, Maybe<&2, Nat>>:
  match xs:
    case None{}: None{}
    case Some{bs}: Some{Some{M.big(bs,256n,acc)}}

def bounded(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, +xs: Maybe<&2, M.Octets>, ha: below(a,16n), hb: below(b,16n), h: valid(xs)) -> valid(A.pair(a,b,xs)):
  match a b xs:
    case Some{x} Some{y} Some{_}: (byte(x,y,ha,hb),h)
    case Some{_} Some{_} None{}: Unit{}
    case Some{_} None{} _: Unit{}
    case None{} _ _: Unit{}

def bounds(+n: Nat, +s: String) -> valid(A.word(n,s)):
  match n s:
    case 0n SNil{}: Unit{}
    case 0n SCon{_,_}: Unit{}
    case 1n+_ SNil{}: Unit{}
    case 1n+_ SCon{Chr{_},SNil{}}: Unit{}
    case 1n+ +k SCon{Chr{+a},SCon{Chr{+b},+rest}}:
      bounded(A.digit(a),A.digit(b),A.word(k,rest),digit(a),digit(b),bounds(k,rest))

def pair(+a: Maybe<&2, Nat>, +b: Maybe<&2, Nat>, +xs: Maybe<&2, M.Octets>, +acc: Nat, +n: Nat, +s: String,
    ih: @v:Nat -> {number(xs,v) == scan(n,s,v) : Maybe<&2, Maybe<&2, Nat>>}) ->
  {number(A.pair(a,b,xs),acc) == advance(a,b,acc,v => scan(n,s,v)) : Maybe<&2, Maybe<&2, Nat>>}:
  match a b xs:
    case Some{x} Some{y} Some{_}: ih((256n * acc + (x * 16n + y) : Nat))
    case Some{x} Some{y} None{}: ih((256n * acc + (x * 16n + y) : Nat))
    case Some{_} None{} _: {==}
    case None{} _ _: {==}

def exact(+n: Nat, +s: String, +acc: Nat) -> {number(A.word(n,s),acc) == scan(n,s,acc) : Maybe<&2, Maybe<&2, Nat>>}:
  match n s:
    case 0n SNil{}: {==}
    case 0n SCon{_,_}: {==}
    case 1n+_ SNil{}: {==}
    case 1n+_ SCon{Chr{_},SNil{}}: {==}
    case 1n+ +k SCon{Chr{+a},SCon{Chr{+b},+rest}}:
      +xs = A.word(k,rest)
      %digit_exact(a) : {number(A.pair(A.digit(a),A.digit(b),xs),acc) == advance(_,hex(b),acc,v => scan(k,rest,v)) : Maybe<&2, Maybe<&2, Nat>>}
      %digit_exact(b) : {number(A.pair(A.digit(a),A.digit(b),xs),acc) == advance(A.digit(a),_,acc,v => scan(k,rest,v)) : Maybe<&2, Maybe<&2, Nat>>}
      pair(A.digit(a),A.digit(b),xs,acc,k,rest,v => exact(k,rest,v))

def decimal(+xs: Maybe<&2, M.Octets>, h: valid(xs)) -> {meaning(A.render(xs)) == number(xs,0n) : Maybe<&2, Maybe<&2, Nat>>}:
  match xs:
    case None{}: {==}
    case Some{+bs}:
      Equal.cong(Maybe<&2, Nat>,Maybe<&2, Maybe<&2, Nat>>,v => Some{v},D.value(Amount.decimal(bs)),Some{M.big(bs,256n,0n)},D.decimal(bs,h))

def prefixed(ok: Bool, +s: String) ->
    valid(A.prefixed(ok,s)) & {number(A.prefixed(ok,s),0n) == expected(ok,s) : Maybe<&2, Maybe<&2, Nat>>}:
  match ok:
    case False{}: (Unit{},{==})
    case True{}: (bounds(32n,s),exact(32n,s,0n))

law word_exact:
  for +s: String
  valid(A.decode(s)) & {number(A.decode(s),0n) == reference(s) : Maybe<&2, Maybe<&2, Nat>>}

def word_exact(s):
  prefixed(String.starts_with(s,"0x"),String.drop(s,2n))

def rendered(+s: String, h: valid(A.decode(s)) & {number(A.decode(s),0n) == reference(s) : Maybe<&2, Maybe<&2, Nat>>}) ->
    {meaning(A.reply(s)) == reference(s) : Maybe<&2, Maybe<&2, Nat>>}:
  (valid_bytes,value) = h
  Equal.trans(Maybe<&2, Maybe<&2, Nat>>,meaning(A.reply(s)),number(A.decode(s),0n),reference(s),decimal(A.decode(s),valid_bytes),value)

def reply_exact(s):
  rendered(s,word_exact(s))
