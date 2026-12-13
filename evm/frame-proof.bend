import Base
import ./intent.bend as Intent
import ./wire.bend as Wire
import ./parse-proof.bend as P
import ./field-proof.bend as F

def Framed(+raw: Intent.Octets, payload: Intent.Octets) -> Type:
  {Wire.packet(payload) == raw : Intent.Octets}

def short_ok(+tag: Nat, +payload: Intent.Octets, +h: P.Checked(Nat.is_lt(F.length(payload), 56n) && Nat.is_eq(tag, 192n+F.length(payload)))) -> Framed(2n <> tag <> payload, payload):
  +n = F.length(payload)
  +short = Nat.is_lt(n, 56n)
  +same = Nat.is_eq(tag, 192n+n)
  %Equal.sym(Nat, tag, 192n+n, P.nat_eq(tag, 192n+n, P.right(short, same, h))) : {Wire.packet(payload) == (2n <> _ <> payload) : Intent.Octets}
  %F.yes(short, P.left(short, same, h)) : {Wire.packet(payload) == Wire.list_packet(_, n, payload) : Intent.Octets}
  {==}

def long_ok(+n: Nat, +payload: Intent.Octets, +h: P.Checked(Bool.not(Nat.is_lt(n, 56n)) && Nat.is_eq(F.length(payload), n))) -> Framed(2n <> 248n <> n <> payload, payload):
  +long = Bool.not(Nat.is_lt(n, 56n))
  +same = Nat.is_eq(F.length(payload), n)
  %Equal.sym(Nat, F.length(payload), n, P.nat_eq(F.length(payload), n, P.right(long, same, h))) : {Wire.list_packet(Nat.is_lt(_, 56n), _, payload) == (2n <> 248n <> n <> payload) : Intent.Octets}
  %Equal.sym(Bool, Nat.is_lt(n, 56n), False{}, F.no(Nat.is_lt(n, 56n), P.left(long, same, h))) : {Wire.list_packet(_, n, payload) == (2n <> 248n <> n <> payload) : Intent.Octets}
  {==}

def short_body(+tag: Nat, +payload: Intent.Octets) -> P.OnDone(Intent.Octets, Intent.short_body(tag, payload), body => Framed(2n <> tag <> payload, body)):
  +n = F.length(payload)
  P.guarded(Intent.Octets, body => Framed(2n <> tag <> payload, body), Nat.is_lt(n, 56n) && Nat.is_eq(tag, 192n+n), "Invalid EIP-1559 list length", Done{payload}, h => short_ok(tag, payload, h))

def long_body(+tail: Intent.Octets) -> P.OnDone(Intent.Octets, Intent.long_body(tail), body => Framed(2n <> 248n <> tail, body)):
  match tail:
    case Nil{}:
      Unit{}
    case Con{n, payload}:
      P.guarded(Intent.Octets, body => Framed(2n <> 248n <> n <> payload, body), Bool.not(Nat.is_lt(n, 56n)) && Nat.is_eq(F.length(payload), n), "Invalid EIP-1559 list length", Done{payload}, h => long_ok(n, payload, h))

def tagged(+kind: Nat, +tag: Nat, +tail: Intent.Octets, +type_two: Bool, +long: Bool, e: {Nat.is_eq(kind, 2n) == type_two : Bool}, l: {Nat.is_eq(tag, 248n) == long : Bool}) -> P.OnDone(Intent.Octets, Intent.tagged_body(type_two, long, tag, tail), body => Framed(kind <> tag <> tail, body)):
  match type_two long:
    case False{} _:
      Unit{}
    case True{} True{}:
      ek = P.nat_eq(kind, 2n, (%Equal.sym(Bool, Nat.is_eq(kind, 2n), True{}, e) : P.Checked(_); Unit{}))
      et = P.nat_eq(tag, 248n, (%Equal.sym(Bool, Nat.is_eq(tag, 248n), True{}, l) : P.Checked(_); Unit{}))
      %Equal.sym(Nat, kind, 2n, ek) : P.OnDone(Intent.Octets, Intent.long_body(tail), body => Framed(_ <> tag <> tail, body))
      %Equal.sym(Nat, tag, 248n, et) : P.OnDone(Intent.Octets, Intent.long_body(tail), body => Framed(2n <> _ <> tail, body))
      long_body(tail)
    case True{} False{}:
      ek = P.nat_eq(kind, 2n, (%Equal.sym(Bool, Nat.is_eq(kind, 2n), True{}, e) : P.Checked(_); Unit{}))
      %Equal.sym(Nat, kind, 2n, ek) : P.OnDone(Intent.Octets, Intent.short_body(tag, tail), body => Framed(_ <> tag <> tail, body))
      short_body(tag, tail)

def body(+raw: Intent.Octets) -> P.OnDone(Intent.Octets, Intent.body(raw), payload => Framed(raw, payload)):
  match raw:
    case Con{kind, Con{tag, tail}}:
      tagged(kind, tag, tail, Nat.is_eq(kind, 2n), Nat.is_eq(tag, 248n), {==}, {==})
    case Con{_, Nil{}}:
      Unit{}
    case Nil{}:
      Unit{}
