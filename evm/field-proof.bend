import Base
import ./wire.bend as Wire
import ./intent.bend as Intent
import ./parse-proof.bend as P

def yes(+b: Bool, h: P.Checked(b)) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      P.impossible({b == True{} : Bool}, h)

def no(+b: Bool, h: P.Checked(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      P.impossible({b == False{} : Bool}, h)

def ge_not_lt(+c: Cmp, h: P.Checked(Cmp.is_ge(c))) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}:
      P.impossible({Cmp.is_lt(c) == False{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def rebuild(+tag: Nat, +base: Nat, h: P.Checked(Bool.not(Nat.is_lt(tag, base)))) -> {Nat.add(base, Nat.sub(tag, base)) == tag : Nat}:
  match tag base:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      P.impossible({Nat.add(base, Nat.sub(tag, base)) == tag : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+t 1n+p:
      +v = Nat.add(p, Nat.sub(t, p))
      %rebuild(t, p, h) : {1n+v == 1n+_ : Nat}
      {==}

def IntField(xs: Intent.Octets, +f: Intent.Field) -> Type:
  {List.append(&2, Nat, Wire.scalar(Intent.bytes(f)), Intent.rest(f)) == xs : Intent.Octets}

def AddressField(xs: Intent.Octets, +f: Intent.Field) -> Type:
  {(148n <> List.append(&2, Nat, Intent.bytes(f), Intent.rest(f))) == xs : Intent.Octets}

def minimum(n: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(n, 1n), 128n, 1n)

def length(x: Intent.Octets) -> Nat:
  List.length(&2, Nat, x)

def scalar_long(+xs: Intent.Octets, h: P.Checked(Intent.head_ge(xs, minimum(length(xs))))) -> {Wire.scalar(xs) == (Nat.add(128n, length(xs)) <> xs) : Intent.Octets}:
  match xs:
    case Nil{}:
      {==}
    case Con{b, Nil{}}:
      %ge_not_lt(Nat.cmp(b, 128n), h) : {Wire.scalar([b]) == Bool.pick(Intent.Octets, _, [b], [129n, b]) : Intent.Octets}
      {==}
    case Con{b, Con{c, tail}}:
      {==}

def scalar_sized(+xs: Intent.Octets, +n: Nat, len: {length(xs) == n : Nat}, h: P.Checked(Intent.head_ge(xs, minimum(n)))) -> {Wire.scalar(xs) == (Nat.add(128n, n) <> xs) : Intent.Octets}:
  cover : P.Checked(Intent.head_ge(xs, minimum(n))) -> {Wire.scalar(xs) == ((128n+n) <> xs) : Intent.Octets} = (%len : @q:P.Checked(Intent.head_ge(xs, minimum(_))) -> {Wire.scalar(xs) == (Nat.add(128n, _) <> xs) : Intent.Octets}; q => scalar_long(xs, q))
  cover(h)

def scalar_split(+tail: Intent.Octets, +n: Nat, +ok: P.Checked(Nat.is_eq(length(List.take(&2, Nat, tail, n)), n) && Intent.head_ge(List.take(&2, Nat, tail, n), minimum(n)))) -> IntField((128n+n) <> tail, Intent.Field{List.take(&2, Nat, tail, n), List.drop(&2, Nat, tail, n)}):
  +v = List.take(&2, Nat, tail, n)
  +t = List.drop(&2, Nat, tail, n)
  +sized = Nat.is_eq(length(v), n)
  +canonical = Intent.head_ge(v, minimum(n))
  +scalar = Wire.scalar(v)
  %Equal.sym(Intent.Octets, scalar, ((128n+n) <> v), scalar_sized(v, n, P.nat_eq(length(v), n, P.left(sized, canonical, ok)), P.right(sized, canonical, ok))) : {List.append(&2, Nat, _, t) == ((128n+n) <> tail) : Intent.Octets}
  %P.join_at(tail, n) : {List.append(&2, Nat, ((128n+n) <> v), t) == ((128n+n) <> _) : Intent.Octets}
  {==}

def integer_long(+within: Bool, +n: Nat, +tail: Intent.Octets) -> P.OnDone(Intent.Field, Intent.integer_payload(within, n, tail), f => IntField((128n+n) <> tail, f)):
  match within:
    case False{}:
      Unit{}
    case True{}:
      +v = List.take(&2, Nat, tail, n)
      P.guarded(Intent.Field, f => IntField((128n+n) <> tail, f), Nat.is_eq(length(v), n) && Intent.head_ge(v, minimum(n)), "Noncanonical or truncated EIP-1559 integer", Done{Intent.Field{v, List.drop(&2, Nat, tail, n)}}, h => scalar_split(tail, n, h))

def integer_small(zero: Bool, +tag: Nat, +tail: Intent.Octets, h: {Nat.is_lt(tag, 128n) == True{} : Bool}) -> P.OnDone(Intent.Field, Intent.small_integer(zero, tag, tail), f => IntField(tag <> tail, f)):
  match zero:
    case True{}:
      Unit{}
    case False{}:
      %h : {List.append(&2, Nat, Wire.scalar([tag]), tail) == List.append(&2, Nat, Bool.pick(Intent.Octets, _, [tag], [129n, tag]), tail) : Intent.Octets}
      {==}

def integer_tagged(+empty: Bool, +small: Bool, +tag: Nat, +width: Nat, +tail: Intent.Octets, e: {Nat.is_eq(tag, 128n) == empty : Bool}, s: {Nat.is_lt(tag, 128n) == small : Bool}) -> P.OnDone(Intent.Field, Intent.tagged_integer(empty, small, tag, width, tail), f => IntField(tag <> tail, f)):
  match empty small:
    case True{} _:
      +eq = P.nat_eq(tag, 128n, (%Equal.sym(Bool, Nat.is_eq(tag, 128n), True{}, e) : P.Checked(_); Unit{}))
      %Equal.sym(Nat, tag, 128n, eq) : {(128n <> tail) == (_ <> tail) : Intent.Octets}
      {==}
    case False{} False{}:
      +n = Nat.sub(tag, 128n)
      %rebuild(tag, 128n, (%Equal.sym(Bool, Nat.is_lt(tag, 128n), False{}, s) : P.Checked(Bool.not(_)); Unit{})) : P.OnDone(Intent.Field, Intent.integer_payload(Nat.is_le(n, width), n, tail), f => IntField(_ <> tail, f))
      integer_long(Nat.is_le(n, width), n, tail)
    case False{} True{}:
      integer_small(Nat.is_eq(tag, 0n), tag, tail, s)

def integer(+xs: Intent.Octets, +width: Nat) -> P.OnDone(Intent.Field, Intent.integer(xs, width), f => IntField(xs, f)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{tag, tail}:
      integer_tagged(Nat.is_eq(tag, 128n), Nat.is_lt(tag, 128n), tag, width, tail, {==}, {==})

def address_payload(+tail: Intent.Octets) -> P.OnDone(Intent.Field, Intent.address_payload(tail), f => AddressField(148n <> tail, f)):
  +v = List.take(&2, Nat, tail, 20n)
  +t = List.drop(&2, Nat, tail, 20n)
  P.guarded(Intent.Field, f => AddressField(148n <> tail, f), Nat.is_eq(length(v), 20n), "Truncated destination address", Done{Intent.Field{v, t}}, h => (%P.join_at(tail, 20n) : {(148n <> List.append(&2, Nat, v, t)) == (148n <> _) : Intent.Octets}; {==}))

def address_tagged(+ok: Bool, +tag: Nat, +tail: Intent.Octets, eq: {Nat.is_eq(tag, 148n) == ok : Bool}) -> P.OnDone(Intent.Field, Intent.tagged_address(ok, tail), f => AddressField(tag <> tail, f)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      h : P.Checked(Nat.is_eq(tag, 148n)) = (%Equal.sym(Bool, Nat.is_eq(tag, 148n), True{}, eq) : P.Checked(_); Unit{})
      %Equal.sym(Nat, tag, 148n, P.nat_eq(tag, 148n, h)) : P.OnDone(Intent.Field, Intent.address_payload(tail), f => AddressField(_ <> tail, f))
      address_payload(tail)

def address(+xs: Intent.Octets) -> P.OnDone(Intent.Field, Intent.address(xs), f => AddressField(xs, f)):
  match xs:
    case Con{tag, tail}:
      address_tagged(Nat.is_eq(tag, 148n), tag, tail, {==})
    case Nil{}:
      Unit{}

def equal_bytes(+a: Intent.Octets, +b: Intent.Octets, +h: P.Checked(Intent.equal_bytes(a, b))) -> {a == b : Intent.Octets}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      P.impossible({a == b : Intent.Octets}, h)
    case Con{_, _} Nil{}:
      P.impossible({a == b : Intent.Octets}, h)
    case Con{x, xs} Con{y, ys}:
      +head = Nat.is_eq(x, y)
      +tail = Intent.equal_bytes(xs, ys)
      %P.nat_eq(x, y, P.left(head, tail, h)) : {(x <> xs) == (_ <> ys) : Intent.Octets}
      %equal_bytes(xs, ys, P.right(head, tail, h)) : {(x <> xs) == (x <> _) : Intent.Octets}
      {==}

def native_only(+xs: Intent.Octets) -> P.OnDone(Unit, Intent.native_only(xs), _ => {[128n, 192n] == xs : Intent.Octets}):
  P.check_evidence(Intent.equal_bytes(xs, [128n, 192n]), "Expected empty calldata and access list for a native transfer", {[128n, 192n] == xs : Intent.Octets}, h => Equal.sym(Intent.Octets, xs, [128n, 192n], equal_bytes(xs, [128n, 192n], h)))
