import Base
import ./network.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def same(+c: U32, +d: U32, e: {U32.is_eq(c, d) == True{} : Bool}) -> {c == d : U32}:
  L.u32_to_nat_inj(c, d, N.eq_of_is_eq(U32.to_nat(c), U32.to_nat(d), (%L.u32_is_eq_nat(c, d) : {_ == True{} : Bool}; e)))

def step(a: Bool, b: Bool, +c: U32, +x: {U32.is_eq(c, 58) == a : Bool}, +y: {U32.is_eq(c, 45) == b : Bool}) ->
  {P.swap(Bool.pick(Char, a, '-', Bool.pick(Char, b, ':', Chr{c}))) == Chr{c} : Char}:
  match a b:
    case True{} _:
      Equal.cong(U32, Char, n => Chr{n}, 58, c, Equal.sym(U32, c, 58, same(c, 58, x)))
    case False{} True{}:
      Equal.cong(U32, Char, n => Chr{n}, 45, c, Equal.sym(U32, c, 45, same(c, 45, y)))
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(c, 58), False{}, x) : {Bool.pick(Char, _, '-', Bool.pick(Char, U32.is_eq(c, 45), ':', Chr{c})) == Chr{c} : Char}
      %Equal.sym(Bool, U32.is_eq(c, 45), False{}, y) : {Bool.pick(Char, _, ':', Chr{c}) == Chr{c} : Char}
      {==}

def twice(+s: String) -> {P.encode(P.encode(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      %step(U32.is_eq(c, 58), U32.is_eq(c, 45), c, {==}, {==}) : {P.encode(P.encode(SCon{Chr{c}, rest})) == SCon{_, rest} : String}
      %twice(rest) : {P.encode(P.encode(SCon{Chr{c}, rest})) == SCon{P.swap(P.swap(Chr{c})), _} : String}
      {==}

law injective:
  for +a: String
  for +b: String
  for eq: {P.encode(a) == P.encode(b) : String}
  {a == b : String}

def injective(a, b, eq):
  %twice(a) : {_ == b : String}
  %twice(b) : {P.encode(P.encode(a)) == _ : String}
  Equal.cong(String, String, P.encode, P.encode(a), P.encode(b), eq)
