import Base
import ./address.bend as Address
import ./bitcoin/address.bend as Bitcoin

def truth(T: Type, x: Bool) -> Type:
  match x:
    case False{}:
      Unit
    case True{}:
      T

def impossible(-T: Type, h: {False{} == True{} : Bool}) -> T:
  %h : truth(T, _)
  Unit{}

def nat.equal(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      impossible({0n == 1n+y : Nat}, h)
    case 1n+x 0n:
      impossible({1n+x == 0n : Nat}, h)
    case 1n+x 1n+y:
      %nat.equal(x, y, h) : {1n+x == 1n+_ : Nat}
      {==}

def and.left(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      impossible({False{} == True{} : Bool}, h)

def and.right(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      impossible({b == True{} : Bool}, h)

def same.exact(+xs: Address.Octets, +ys: Address.Octets, +h: {Bitcoin.same(xs, ys) == True{} : Bool}) -> {xs == ys : Address.Octets}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, yt}:
      impossible({[] == y <> yt : Address.Octets}, h)
    case Con{x, xt} Nil{}:
      impossible({x <> xt == [] : Address.Octets}, h)
    case Con{x, xt} Con{y, yt}:
      %nat.equal(x, y, and.left(Nat.is_eq(x, y), Bitcoin.same(xt, yt), h)) : {x <> xt == _ <> yt : Address.Octets}
      %same.exact(xt, yt, and.right(Nat.is_eq(x, y), Bitcoin.same(xt, yt), h)) : {x <> xt == x <> _ : Address.Octets}
      {==}

def agrees(-expected: Address.Octets, -text: String, -decoded: Maybe<&2, Address.Octets>, output: Maybe<&2, String>) -> Type:
  match output:
    case None{}:
      Unit
    case Some{shown}:
      {shown == text : String} & {decoded == Some{expected} : Maybe<&2, Address.Octets>}

def verified.if(+expected: Address.Octets, +actual: Address.Octets, +text: String, +ok: Bool, check: {Bitcoin.same(expected, actual) == ok : Bool}) -> agrees(expected, text, Some{actual}, Address.verified.if(ok, text)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      ({==}, %same.exact(expected, actual, check) : {Some{_} == Some{expected} : Maybe<&2, Address.Octets>}; {==})

def verified(+expected: Address.Octets, +text: String, +decoded: Maybe<&2, Address.Octets>) -> agrees(expected, text, decoded, Address.verified(expected, text, decoded)):
  match decoded:
    case None{}:
      Unit{}
    case Some{actual}:
      verified.if(expected, actual, text, Bitcoin.same(expected, actual), {==})

def roundtrip.ok(-expected: Address.Octets, -text: String, decode: String -> Maybe<&2, Address.Octets>, result: Maybe<&2, String>) -> Type:
  match result:
    case None{}:
      Unit
    case Some{shown}:
      {shown == text : String} & {decode(shown) == Some{expected} : Maybe<&2, Address.Octets>}

def roundtrip.from(+expected: Address.Octets, +text: String, -decode: String -> Maybe<&2, Address.Octets>, +result: Maybe<&2, String>, proof: agrees(expected, text, decode(text), result)) -> roundtrip.ok(expected, text, decode, result):
  match result:
    case None{}:
      Unit{}
    case Some{shown}:
      (+eq, decoded) = proof
      (eq, Equal.trans(Maybe<&2, Address.Octets>, decode(shown), decode(text), Some{expected},
        Equal.cong(String, Maybe<&2, Address.Octets>, s => decode(s), shown, text, eq), decoded))

def roundtrip(+expected: Address.Octets, +text: String, -decode: String -> Maybe<&2, Address.Octets>, +decoded: Maybe<&2, Address.Octets>, eq: {decoded == decode(text) : Maybe<&2, Address.Octets>}) -> roundtrip.ok(expected, text, decode, Address.verified(expected, text, decoded)):
  proof : agrees(expected, text, decode(text), Address.verified(expected, text, decoded)) =
    (%eq : agrees(expected, text, _, Address.verified(expected, text, decoded)); verified(expected, text, decoded))
  roundtrip.from(expected, text, decode, Address.verified(expected, text, decoded), proof)
