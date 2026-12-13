import Base
import ./LAWS.bend as Laws
import ./wire.bend as Wire

def append_size(+xs: Wire.Octets, +ys: Wire.Octets) -> {Laws.size(xs, ys) == List.length(&2, Nat, List.append(&2, Nat, xs, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, t}:
      %append_size(t, ys) : {1n+Laws.size(t, ys) == 1n+_ : Nat}
      {==}

def take_zero(+xs: Wire.Octets) -> {List.take(&2, Nat, xs, 0n) == [] : Wire.Octets}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def take_append(+xs: Wire.Octets, +ys: Wire.Octets) -> {List.take(&2, Nat, List.append(&2, Nat, xs, ys), List.length(&2, Nat, xs)) == xs : Wire.Octets}:
  match xs:
    case Nil{}:
      take_zero(ys)
    case Con{h, t}:
      +prefix = List.take(&2, Nat, List.append(&2, Nat, t, ys), List.length(&2, Nat, t))
      %take_append(t, ys) : {(h <> prefix) == (h <> _) : Wire.Octets}
      {==}

def drop_zero(+xs: Wire.Octets) -> {List.drop(&2, Nat, xs, 0n) == xs : Wire.Octets}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def drop_append(+xs: Wire.Octets, +ys: Wire.Octets) -> {List.drop(&2, Nat, List.append(&2, Nat, xs, ys), List.length(&2, Nat, xs)) == ys : Wire.Octets}:
  match xs:
    case Nil{}:
      drop_zero(ys)
    case Con{_, t}:
      drop_append(t, ys)

def split_frame(+framing: Wire.Octets, +payload: Wire.Octets, +sig: Wire.Octets) ->
  {Laws.observe(List.length(&2, Nat, framing), List.length(&2, Nat, payload), List.append(&2, Nat, framing, List.append(&2, Nat, payload, sig))) == (framing, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}:
  +tail = List.append(&2, Nat, payload, sig)
  +raw = List.append(&2, Nat, framing, tail)
  +width = List.length(&2, Nat, framing)
  +body = List.drop(&2, Nat, raw, width)
  +n = List.length(&2, Nat, payload)
  %Equal.sym(Wire.Octets, List.take(&2, Nat, raw, width), framing, take_append(framing, tail)) :
    {(_, (List.take(&2, Nat, body, n), List.drop(&2, Nat, body, n))) == (framing, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  %Equal.sym(Wire.Octets, body, tail, drop_append(framing, tail)) :
    {(framing, (List.take(&2, Nat, _, n), List.drop(&2, Nat, _, n))) == (framing, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  %take_append(payload, sig) : {(framing, (List.take(&2, Nat, tail, n), List.drop(&2, Nat, tail, n))) == (framing, (_, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  %drop_append(payload, sig) : {(framing, (List.take(&2, Nat, tail, n), List.drop(&2, Nat, tail, n))) == (framing, (List.take(&2, Nat, tail, n), _)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  {==}

def frame(+short: Bool, +n: Nat, +payload: Wire.Octets, +sig: Wire.Octets) ->
  {Laws.observe(List.length(&2, Nat, Laws.header(short, n)), List.length(&2, Nat, payload), Wire.list_packet(short, n, List.append(&2, Nat, payload, sig))) == (Laws.header(short, n), (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}:
  match short:
    case True{}:
      split_frame([2n, 192n+n], payload, sig)
    case False{}:
      split_frame([2n, 248n, n], payload, sig)

def Laws.adds_signature(payload, sig, fits):
  +n = Laws.size(payload, sig)
  +header = Laws.header(Nat.is_lt(n, 56n), n)
  %append_size(payload, sig) :
    {Laws.observe(List.length(&2, Nat, header), List.length(&2, Nat, payload), Wire.list_packet(Nat.is_lt(_, 56n), _, List.append(&2, Nat, payload, sig))) == (header, (payload, sig)) : Wire.Octets & (Wire.Octets & Wire.Octets)}
  frame(Nat.is_lt(n, 56n), n, payload, sig)
