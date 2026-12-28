import Base
import ./vote.bend as V
import ./typed.bend as T
import ./typed-schema.bend as S
import ./intent.bend as I
import ../wallet/evm-auth-proof.bend as A
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as Str
import bend-mathlib@0.8.0.0/nat.bend as N
import ./vote-proof.bend as Q
import ../preimage.bend as P
import ./token.bend as Token
import ./grant.bend as Grant
import ../hype/intent.bend as Spot
import ../amount.bend as Amount
import ../amount-proof.bend as Decimal
import ../amount-math.bend as M
import ../decoding.bend as D
import ../wallet/change-number-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L

def bounded(+xs: T.Bytes, +h: Q.yes(V.digits(xs))) -> M.bounded(xs, 256n):
  match xs:
    case Nil{}: Unit{}
    case x <> rest:
      +a = Nat.is_lt(x, 256n)
      +b = V.digits(rest)
      (B.eq_true_of_and_left(a, b, h), bounded(rest, B.eq_true_of_and_right(a, b, h)))

def width(+xs: T.Bytes, +h: Q.yes(V.sized(xs, 32n))) -> W.word(xs):
  +a = V.digits(xs)
  +b = Nat.is_eq(W.len(xs), 32n)
  Q.both(W.digits(xs), b, W.bounds(xs, bounded(xs, B.eq_true_of_and_left(a, b, h))), B.eq_true_of_and_right(a, b, h))

def number(m: Maybe<&2, Nat>) -> Nat:
  match m:
    case None{}: 0n
    case Some{x}: x

def read_number(+xs: T.Bytes, h: Q.yes(V.sized(xs, 32n))) -> {number(Decimal.value(Amount.decimal(xs))) == W.value(xs) : Nat}:
  valid = bounded(xs, B.eq_true_of_and_left(V.digits(xs), Nat.is_eq(W.len(xs), 32n), h))
  Equal.cong(Maybe<&2, Nat>, Nat, number, Decimal.value(Amount.decimal(xs)), Some{W.value(xs)}, Decimal.decimal(xs, valid))

def decimal(+x: T.Bytes, +y: T.Bytes, +hx: Q.yes(V.sized(x, 32n)), +hy: Q.yes(V.sized(y, 32n)),
    eq: {Amount.decimal(x) == Amount.decimal(y) : String}) -> {x == y : T.Bytes}:
  +v = W.value(x)
  +w = W.value(y)
  same : {v == w : Nat} = (
    %read_number(x, hx) : {_ == w : Nat}
    %read_number(y, hy) : {number(Decimal.value(Amount.decimal(x))) == _ : Nat}
    %eq : {number(Decimal.value(Amount.decimal(x))) == number(Decimal.value(_)) : Nat}
    {==})
  A.exact(x, y, (%Equal.sym(Bool, I.equal_bytes(x, y), Nat.is_eq(v, w), W.same(x, y, width(x, hx), width(y, hy))) : Q.yes(_)
    %same : Q.yes(Nat.is_eq(v, _))
    N.is_eq_refl(v)))

def strip(s: String) -> T.Bytes:
  match s:
    case SNil{}: []
    case SCon{_, SNil{}}: []
    case SCon{Chr{c}, SCon{d, rest}}: U32.to_nat(c) <> strip(SCon{d, rest})

def strip_step(+x: Nat, +s: String) -> {strip(SCon{Chr{U32.from_nat(x)}, s ++ "\""}) == (U32.to_nat(U32.from_nat(x)) <> strip(s ++ "\"")) : T.Bytes}:
  match s:
    case SNil{}: {==}
    case SCon{_, _}: {==}

def label(+xs: T.Bytes, h: Q.yes(V.printable(xs))) -> {strip(V.ascii(xs) ++ "\"") == xs : T.Bytes}:
  match xs:
    case Nil{}: {==}
    case +x <> +rest:
      +lt = Nat.is_lt(x, 127n)
      +p = V.printable(rest)
      +more = B.eq_true_of_and_right(Nat.is_le(32n, x), lt && p, h)
      small = B.eq_true_of_and_left(lt, p, more)
      bound = N.lt_trans(x, U32.to_nat(127), L.pow2(32n), small, L.u32_to_nat_lt(127))
      step = label(rest, B.eq_true_of_and_right(lt, p, more))
      %L.u32_to_from_nat(x, bound) : {strip(V.ascii(x <> rest) ++ "\"") == (_ <> rest) : T.Bytes}
      %step : {strip(V.ascii(x <> rest) ++ "\"") == (U32.to_nat(U32.from_nat(x)) <> _) : T.Bytes}
      strip_step(x, V.ascii(rest))

def read_address(+x: T.Bytes, +m: Maybe<&2, T.Bytes>, ok: Q.yes(V.decoded(x, m))) -> {m == Some{x} : Maybe<&2, T.Bytes>}:
  match m:
    case None{}: Empty.absurd({m == Some{x} : Maybe<&2, T.Bytes>}, B.false_ne_true()(ok))
    case Some{y}:
      %A.exact(x, y, ok) : {Some{_} == Some{x} : Maybe<&2, T.Bytes>}
      {==}

def recover_choice(+s: String) -> V.Choice:
  Bool.pick(V.Choice, String.eq(s, "against (0)"), V.Against{}, Bool.pick(V.Choice, String.eq(s, "for (1)"), V.For{}, V.Abstain{}))

def choice(+c: V.Choice) -> {recover_choice(V.word(c)) == c : V.Choice}:
  match c:
    case V.Against{}: {==}
    case V.For{}: {==}
    case V.Abstain{}: {==}

def drop(n: Nat, s: String) -> String:
  match n s:
    case 0n _: s
    case 1n+_ SNil{}: ""
    case 1n+p SCon{_, tail}: drop(p, tail)

def nonce(+a: Maybe<&2, T.Bytes>, +b: Maybe<&2, T.Bytes>, ha: Q.yes(V.counter(a)), hb: Q.yes(V.counter(b)),
    eq: {V.nonce_line(a) == V.nonce_line(b) : String}) -> {a == b : Maybe<&2, T.Bytes>}:
  match a b:
    case None{} None{}: {==}
    case None{} Some{_}: Empty.absurd({a == b : Maybe<&2, T.Bytes>}, B.false_ne_true()(Equal.cong(String, Bool, s => String.starts_with(s, "Nonce: "), V.nonce_line(a), V.nonce_line(b), eq)))
    case Some{_} None{}: Empty.absurd({a == b : Maybe<&2, T.Bytes>}, B.false_ne_true()(Equal.cong(String, Bool, s => String.starts_with(s, "No voter"), V.nonce_line(a), V.nonce_line(b), eq)))
    case Some{x} Some{y}:
      same = Equal.cong(String, String, s => drop(7n, s), V.nonce_line(a), V.nonce_line(b), eq)
      Equal.cong(T.Bytes, Maybe<&2, T.Bytes>, z => Some{z}, x, y, decimal(x, y, ha, hb, same))

# Truncating a proposal or hiding nonce zero makes distinct requests look identical.
law reviewed:
  for +a: T.Document
  for +b: T.Document
  for +i: I.Network
  for +j: I.Network
  for +g: T.Bytes
  for +h: T.Bytes
  for +s: T.Bytes
  for +x: V.Vote
  for +y: V.Vote
  for left: {V.decide(a, i, g, s) == Some{x} : V.Decision}
  for right: {V.decide(b, j, h, s) == Some{y} : V.Decision}
  for scope: {V.scope(i) == V.scope(j) : String}
  for same: {V.lines(i, g, s, x) == V.lines(j, h, s, y) : V.Lines}
  {T.signing(a) == T.signing(b) : P.Preimage}

# Base 8453 and 84532 share a decimal prefix, and spotSend also signs typed data.
law separate:
  for +i: I.Network
  for +j: I.Network
  for +mainnet: Bool
  {String.eq(V.scope(i), I.scope(j)) == False{} : Bool} &
  {String.eq(V.scope(i), Token.scope(j)) == False{} : Bool} &
  {String.eq(V.scope(i), Grant.scope(j)) == False{} : Bool} &
  {String.eq(V.scope(i), Spot.network_scope(mainnet)) == False{} : Bool}

def line(xs: V.Lines, i: Nat) -> String:
  match xs i:
    case Nil{} _: ""
    case x <> _ 0n: x
    case _ <> rest 1n+p: line(rest, p)

def field(+a: V.Lines, +b: V.Lines, +i: Nat, +skip: Nat, same: {a == b : V.Lines}) ->
    {drop(skip, line(a, i)) == drop(skip, line(b, i)) : String}:
  Equal.cong(V.Lines, String, xs => drop(skip, line(xs, i)), a, b, same)

def quoted(+x: T.Bytes, h: Q.yes(V.label(x))) -> {strip(V.ascii(x) ++ "\"") == x : T.Bytes}:
  label(x, B.eq_true_of_and_right(Nat.is_le(List.length(&2, Nat, x), 64n), V.printable(x), h))

def label_eq(+x: T.Bytes, +y: T.Bytes, hx: Q.yes(V.label(x)), hy: Q.yes(V.label(y)),
    eq: {V.ascii(x) ++ "\"" == V.ascii(y) ++ "\"" : String}) -> {x == y : T.Bytes}:
  %quoted(x, hx) : {_ == y : T.Bytes}
  %quoted(y, hy) : {strip(V.ascii(x) ++ "\"") == _ : T.Bytes}
  Equal.cong(String, T.Bytes, strip, V.ascii(x) ++ "\"", V.ascii(y) ++ "\"", eq)

def choice_eq(+x: V.Choice, +y: V.Choice, eq: {V.word(x) == V.word(y) : String}) -> {x == y : V.Choice}:
  %choice(x) : {_ == y : V.Choice}
  %choice(y) : {recover_choice(V.word(x)) == _ : V.Choice}
  Equal.cong(String, V.Choice, z => recover_choice(z), V.word(x), V.word(y), eq)

def pins(+g: T.Bytes, s: T.Bytes) -> Bool:
  V.sized(g, 20n) && (V.sized(s, 20n) && V.decoded(g, D.hex(D.hex_encode(g))))

def address(+g: T.Bytes, +s: T.Bytes, ok: Q.yes(pins(g, s))) -> {D.hex(D.hex_encode(g)) == Some{g} : Maybe<&2, T.Bytes>}:
  +m = D.hex(D.hex_encode(g))
  +valid = V.decoded(g, m)
  +size = V.sized(s, 20n)
  read_address(g, m, B.eq_true_of_and_right(size, valid, B.eq_true_of_and_right(V.sized(g, 20n), size && valid, ok)))

def bytes(m: Maybe<&2, T.Bytes>) -> T.Bytes:
  match m:
    case None{}: []
    case Some{xs}: xs

def governor(+g: T.Bytes, +h: T.Bytes, +s: T.Bytes, a: Q.yes(pins(g, s)), b: Q.yes(pins(h, s)), eq: {D.hex_encode(g) == D.hex_encode(h) : String}) -> {g == h : T.Bytes}:
  Equal.cong(Maybe<&2, T.Bytes>, T.Bytes, bytes, Some{g}, Some{h}, (
    %address(g, s, a) : {_ == Some{h} : Maybe<&2, T.Bytes>}
    %address(h, s, b) : {D.hex(D.hex_encode(g)) == _ : Maybe<&2, T.Bytes>}
    Equal.cong(String, Maybe<&2, T.Bytes>, z => D.hex(z), D.hex_encode(g), D.hex_encode(h), eq)))

def names(x: V.Vote) -> Bool:
  V.Vote{a, b, _, _, _} = x
  V.label(a) && V.label(b)

def numbers(x: V.Vote) -> Bool:
  V.Vote{_, _, id, _, n} = x
  V.sized(id, 32n) && V.counter(n)

def displayed(+g: T.Bytes, +s: T.Bytes, +x: V.Vote, ok: Q.yes(V.valid(g, s, x))) -> Q.yes(names(x) && numbers(x)):
  V.Vote{_, _, _, _, _} = x
  B.eq_true_of_and_right(pins(g, s), names(x) && numbers(x), ok)

def pinned(+g: T.Bytes, +s: T.Bytes, +x: V.Vote, ok: Q.yes(V.valid(g, s, x))) -> Q.yes(pins(g, s)):
  V.Vote{_, _, _, _, _} = x
  B.eq_true_of_and_left(pins(g, s), names(x) && numbers(x), ok)

def visible(+i: I.Network, +j: I.Network, +g: T.Bytes, +h: T.Bytes, +s: T.Bytes, +x: V.Vote, +y: V.Vote,
    +hx: Q.yes(V.valid(g, s, x)), +hy: Q.yes(V.valid(h, s, y)), +same: {V.lines(i, g, s, x) == V.lines(j, h, s, y) : V.Lines}) -> {x == y : V.Vote}:
  V.Vote{a, b, id, c, n} = x
  V.Vote{d, e, pid, f, m} = y
  +l = V.lines(i, g, s, x)
  +r = V.lines(j, h, s, y)
  +p = displayed(g, s, x, hx)
  +q = displayed(h, s, y, hy)
  +na = B.eq_true_of_and_left(names(x), numbers(x), p)
  +nb = B.eq_true_of_and_left(names(y), numbers(y), q)
  +va = B.eq_true_of_and_right(names(x), numbers(x), p)
  +vb = B.eq_true_of_and_right(names(y), numbers(y), q)
  app = label_eq(a, d, B.eq_true_of_and_left(V.label(a), V.label(b), na), B.eq_true_of_and_left(V.label(d), V.label(e), nb), field(l, r, 3n, 6n, same))
  ver = label_eq(b, e, B.eq_true_of_and_right(V.label(a), V.label(b), na), B.eq_true_of_and_right(V.label(d), V.label(e), nb), field(l, r, 4n, 10n, same))
  proposal = decimal(id, pid, B.eq_true_of_and_left(V.sized(id, 32n), V.counter(n), va), B.eq_true_of_and_left(V.sized(pid, 32n), V.counter(m), vb), field(l, r, 5n, 13n, same))
  choice = choice_eq(c, f, field(l, r, 6n, 8n, same))
  counter = nonce(n, m, B.eq_true_of_and_right(V.sized(id, 32n), V.counter(n), va), B.eq_true_of_and_right(V.sized(pid, 32n), V.counter(m), vb), field(l, r, 8n, 0n, same))
  %app : {x == V.Vote{_, e, pid, f, m} : V.Vote}
  %ver : {x == V.Vote{a, _, pid, f, m} : V.Vote}
  %proposal : {x == V.Vote{a, b, _, f, m} : V.Vote}
  %choice : {x == V.Vote{a, b, id, _, m} : V.Vote}
  %counter : {x == V.Vote{a, b, id, c, _} : V.Vote}
  {==}

def profile(m: Maybe<&2, I.Network>) -> I.Network:
  match m:
    case None{}: I.Ethereum{}
    case Some{i}: i

def network(+i: I.Network) -> {profile(I.lookup(drop(5n, V.scope(i)))) == i : I.Network}:
  match i:
    case I.Ethereum{}: {==}
    case I.Sepolia{}: {==}
    case I.HyperEVM{}: {==}
    case I.HyperEVMMainnet{}: {==}
    case I.BaseMainnet{}: {==}
    case I.BaseSepolia{}: {==}

def network_eq(+i: I.Network, +j: I.Network, eq: {V.scope(i) == V.scope(j) : String}) -> {i == j : I.Network}:
  %network(i) : {_ == j : I.Network}
  %network(j) : {profile(I.lookup(drop(5n, V.scope(i)))) == _ : I.Network}
  Equal.cong(String, I.Network, s => profile(I.lookup(drop(5n, s))), V.scope(i), V.scope(j), eq)

def address_line(+i: I.Network, +j: I.Network, +g: T.Bytes, +h: T.Bytes, +s: T.Bytes, +x: V.Vote, +y: V.Vote,
    same: {V.lines(i, g, s, x) == V.lines(j, h, s, y) : V.Lines}) -> {D.hex_encode(g) == D.hex_encode(h) : String}:
  V.Vote{_, _, _, _, _} = x
  V.Vote{_, _, _, _, _} = y
  field(V.lines(i, g, s, x), V.lines(j, h, s, y), 2n, 12n, same)

def agree(+a: T.Document, +b: T.Document, +i: I.Network, +j: I.Network, +g: T.Bytes, +h: T.Bytes, +s: T.Bytes, +x: V.Vote, +y: V.Vote,
    left: {a == V.ballot(i, g, s, x) : T.Document} & Q.yes(V.valid(g, s, x)),
    right: {b == V.ballot(j, h, s, y) : T.Document} & Q.yes(V.valid(h, s, y)),
    scope: {V.scope(i) == V.scope(j) : String}, +same: {V.lines(i, g, s, x) == V.lines(j, h, s, y) : V.Lines}) -> {a == b : T.Document}:
  (da, +hx) = left
  (db, +hy) = right
  addr = address_line(i, j, g, h, s, x, y, same)
  gov = governor(g, h, s, pinned(g, s, x, hx), pinned(h, s, y, hy), addr)
  %Equal.sym(T.Document, a, V.ballot(i, g, s, x), da) : {_ == b : T.Document}
  %Equal.sym(T.Document, b, V.ballot(j, h, s, y), db) : {V.ballot(i, g, s, x) == _ : T.Document}
  %network_eq(i, j, scope) : {V.ballot(i, g, s, x) == V.ballot(_, h, s, y) : T.Document}
  %gov : {V.ballot(i, g, s, x) == V.ballot(i, _, s, y) : T.Document}
  %visible(i, j, g, h, s, x, y, hx, hy, same) : {V.ballot(i, g, s, x) == V.ballot(i, g, s, _) : T.Document}
  {==}

def reviewed(a, b, i, j, g, h, s, x, y, left, right, scope, same):
  Equal.cong(T.Document, P.Preimage, T.signing, a, b, agree(a, b, i, j, g, h, s, x, y,
    Q.sound(V.candidate(a), a, i, g, s, x, left), Q.sound(V.candidate(b), b, j, h, s, y, right), scope, same))

def spot(+i: I.Network, +mainnet: Bool) -> {String.eq(V.scope(i), Spot.network_scope(mainnet)) == False{} : Bool}:
  match mainnet:
    case True{}: {==}
    case False{}: {==}

def separate(i, j, mainnet):
  match j:
    case I.Ethereum{}: ({==}, {==}, {==}, spot(i, mainnet))
    case I.Sepolia{}: ({==}, {==}, {==}, spot(i, mainnet))
    case I.HyperEVM{}: ({==}, {==}, {==}, spot(i, mainnet))
    case I.HyperEVMMainnet{}: ({==}, {==}, {==}, spot(i, mainnet))
    case I.BaseMainnet{}: ({==}, {==}, {==}, spot(i, mainnet))
    case I.BaseSepolia{}: ({==}, {==}, {==}, spot(i, mainnet))
