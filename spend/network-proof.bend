import Base
import ./network.bend as P
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B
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

law sol_group:
  for a: String
  for b: String
  {P.group("sol:" ++ a) == P.group("sol:" ++ b) : String}

def sol_group(a, b):
  {==}

law bitcoin_group:
  {P.group("btc:testnet") == P.group("btc:signet") : String} &
  {P.group("btc:testnet") == P.group("btc:regtest") : String}

def bitcoin_group():
  ({==}, {==})

def member(xs: List<&2, String>, +x: String) -> Bool:
  match xs:
    case Nil{}: False{}
    case y <> rest: String.eq(y, x) || member(rest, x)

def alone(xs: List<&2, String>, +net: String) -> Type:
  match xs:
    case Nil{}: Unit
    case +x <> rest:
      {Bool.not(String.eq(P.group(x), P.group(net))) || String.eq(x, net) == True{} : Bool} & alone(rest, net)

def exact(result: Maybe<&2, String>, xs: List<&2, String>, +net: String) -> Type:
  match result:
    case None{}: alone(xs, net)
    case Some{+x}:
      {member(xs, x) == True{} : Bool} & {P.group(x) == P.group(net) : String} & {String.eq(x, net) == False{} : Bool}

def skip(result: Maybe<&2, String>, +x: String, +xs: List<&2, String>, +net: String,
    safe: {Bool.not(String.eq(P.group(x), P.group(net))) || String.eq(x, net) == True{} : Bool},
    ih: exact(result, xs, net)) -> exact(result, x <> xs, net):
  match result:
    case None{}: (safe, ih)
    case Some{+y}:
      (hit, same, diff) = ih
      here : {member(x <> xs, y) == True{} : Bool} =
        (%Equal.sym(Bool, member(xs, y), True{}, hit) : {String.eq(x, y) || _ == True{} : Bool}
         B.or_true(String.eq(x, y)))
      (here, same, diff)

def inspect(+g: Bool, +e: Bool, +x: String, +xs: List<&2, String>, +net: String,
    ge: {String.eq(P.group(x), P.group(net)) == g : Bool}, eq: {String.eq(x, net) == e : Bool},
    ih: exact(P.conflict(xs, net), xs, net)) ->
    exact(Bool.pick(Unit -> Maybe<&2, String>, g && Bool.not(e), _ => Some{x}, _ => P.conflict(xs, net))(Unit{}), x <> xs, net):
  match g e:
    case True{} False{}:
      hit : {member(x <> xs, x) == True{} : Bool} =
        (%S.eq_refl_sym(x) : {_ || member(xs, x) == True{} : Bool}
         {==})
      (hit, S.eq_of_eq_true(P.group(x), P.group(net), ge), eq)
    case True{} True{}:
      skip(P.conflict(xs, net), x, xs, net,
        (%Equal.sym(Bool, String.eq(x, net), True{}, eq) : {Bool.not(String.eq(P.group(x), P.group(net))) || _ == True{} : Bool}
         B.or_true(Bool.not(String.eq(P.group(x), P.group(net))))), ih)
    case False{} _:
      skip(P.conflict(xs, net), x, xs, net,
        (%Equal.sym(Bool, String.eq(P.group(x), P.group(net)), False{}, ge) : {Bool.not(_) || String.eq(x, net) == True{} : Bool}
         {==}), ih)

law conflict_exact:
  for +xs: List<&2, String>
  for +net: String
  exact(P.conflict(xs, net), xs, net)

def conflict_exact(xs, net):
  match xs:
    case Nil{}: Unit{}
    case +x <> +rest:
      inspect(String.eq(P.group(x), P.group(net)), String.eq(x, net), x, rest, net, {==}, {==}, conflict_exact(rest, net))
