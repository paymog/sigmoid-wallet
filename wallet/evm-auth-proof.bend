import Base
import ./evm-auth.bend as A
import ../evm/intent.bend as I
import ../evm/wire.bend as Wire
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B

def exact(+x: I.Octets, +y: I.Octets, +h: {I.equal_bytes(x, y) == True{} : Bool}) -> {x == y : I.Octets}:
  match x y:
    case Nil{} Nil{}:
      {==}
    case Con{a, xs} Con{b, ys}:
      +head = Nat.is_eq(a, b)
      +tail = I.equal_bytes(xs, ys)
      %N.eq_of_is_eq(a, b, B.eq_true_of_and_left(head, tail, h)) : {(a <> xs) == (_ <> ys) : I.Octets}
      %exact(xs, ys, B.eq_true_of_and_right(head, tail, h)) : {(a <> xs) == (a <> _) : I.Octets}
      {==}
    case Nil{} Con{_, _}:
      Empty.absurd({x == y : I.Octets}, B.false_ne_true()(h))
    case Con{_, _} Nil{}:
      Empty.absurd({x == y : I.Octets}, B.false_ne_true()(h))

def refl(+x: I.Octets) -> {I.equal_bytes(x, x) == True{} : Bool}:
  match x:
    case Nil{}:
      {==}
    case Con{a, xs}:
      %N.is_eq_refl_sym(a) : {Bool.and(_, I.equal_bytes(xs, xs)) == True{} : Bool}
      refl(xs)

law only_approved:
  for +sender: String
  for +recovered: String
  for +payload: I.Octets
  for +sig: I.Octets
  for +raw: I.Octets
  for +h: {A.authorize(sender, recovered, payload, sig, raw) == True{} : Bool}
  {sender == recovered : String} & {Wire.signed_packet(payload, sig) == raw : I.Octets}

def only_approved(sender, recovered, payload, sig, raw, h):
  +a = String.eq(sender, recovered)
  +packet = Wire.signed_packet(payload, sig)
  +b = I.equal_bytes(packet, raw)
  (S.eq_of_eq_true(sender, recovered, B.eq_true_of_and_left(a, b, h)), exact(packet, raw, B.eq_true_of_and_right(a, b, h)))

law accepts_approved:
  for +sender: String
  for +payload: I.Octets
  for +sig: I.Octets
  {A.authorize(sender, sender, payload, sig, Wire.signed_packet(payload, sig)) == True{} : Bool}

def accepts_approved(sender, payload, sig):
  +packet = Wire.signed_packet(payload, sig)
  %S.eq_refl_sym(sender) : {Bool.and(_, I.equal_bytes(packet, packet)) == True{} : Bool}
  refl(packet)
