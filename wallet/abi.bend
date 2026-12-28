import Base
import ../amount.bend as Amount
import ../decoding.bend as D

def next(d: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match d:
    case None{}: None{}
    case Some{n}: Some{1n+n}

def choose(hit: Bool, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match hit:
    case True{}: Some{0n}
    case False{}: next(rest(Unit{}))

def lookup(+c: U32, alphabet: String) -> Maybe<&2, Nat>:
  match alphabet:
    case SNil{}: None{}
    case SCon{Chr{x},rest}:
      choose(U32.is_eq(c,x), _ => lookup(c,rest))

def digit(c: U32) -> Maybe<&2, Nat>:
  lookup(D.lower(c), "0123456789abcdef")

def pair(hi: Maybe<&2, Nat>, lo: Maybe<&2, Nat>, tail: Maybe<&2, D.Octets>) -> Maybe<&2, D.Octets>:
  match hi lo tail:
    case Some{a} Some{b} Some{xs}: Some{(a * 16n + b : Nat) <> xs}
    case _ _ _: None{}

def word(n: Nat, s: String) -> Maybe<&2, D.Octets>:
  match n s:
    case 0n SNil{}: Some{[]}
    case 1n+k SCon{Chr{a},SCon{Chr{b},rest}}: pair(digit(a),digit(b),word(k,rest))
    case _ _: None{}

def render(xs: Maybe<&2, D.Octets>) -> Maybe<&2, String>:
  match xs:
    case None{}: None{}
    case Some{bytes}: Some{Amount.decimal(bytes)}

def prefixed(ok: Bool, s: String) -> Maybe<&2, D.Octets>:
  match ok:
    case True{}: word(32n,s)
    case False{}: None{}

def decode(+s: String) -> Maybe<&2, D.Octets>:
  prefixed(String.starts_with(s,"0x"),String.drop(s,2n))

def reply(s: String) -> Maybe<&2, String>:
  render(decode(s))

def boolean(value: Maybe<&2, String>) -> Maybe<&2, Bool>:
  match value:
    case Some{"1"}: Some{True{}}
    case Some{"0"}: Some{False{}}
    case _: None{}
