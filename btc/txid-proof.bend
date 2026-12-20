import Base
import ./policy.bend as P
import ./vout-proof.bend as V
import ../spend/decimal-proof.bend as D
import ../spend/ledger-proof.bend as LP
import ../spend/ledger.bend as L
import ../spend/rules.bend as R
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as W
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/list.bend as M

def Hash() -> Data:
  List<&2, Nat>

def both(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def octets(xs: Hash) -> Data:
  match xs:
    case Nil{}: Unit
    case b <> t: both(N.lt(b, 256n), octets(t))

def valid(+h: Hash, i: Nat) -> Data:
  Sigma<&2, &2, {List.length(&2, Nat, h) == 32n : Nat}, _ => Sigma<&2, &2, octets(List.reverse(&2, Nat, h)), _ => N.lt(i, W.pow2(32n))>>

def nibble(n: Nat) -> Char:
  Bytes.nibble(U32.from_nat(n))

def value(c: Char) -> Nat:
  +x = Char.to_u32(c)
  U32.to_nat(U32.sub(x, Bool.pick(U32, U32.is_lt(x, 97), 48, 87)))

def digit(+c: Char, n: Nat) -> Type:
  {value(c) == n : Nat} & {Bool.or(Char.is_digit(c), String.contains("abcdef", SCon{c, ""})) == True{} : Bool} &
  {Char.is_eq(c, ':') == False{} : Bool}

def alphabet(+n: Nat, h: N.lt(n, 16n)) -> digit(nibble(n), n):
  match n:
    case 0n: ({==}, {==}, {==})
    case 1n: ({==}, {==}, {==})
    case 2n: ({==}, {==}, {==})
    case 3n: ({==}, {==}, {==})
    case 4n: ({==}, {==}, {==})
    case 5n: ({==}, {==}, {==})
    case 6n: ({==}, {==}, {==})
    case 7n: ({==}, {==}, {==})
    case 8n: ({==}, {==}, {==})
    case 9n: ({==}, {==}, {==})
    case 10n: ({==}, {==}, {==})
    case 11n: ({==}, {==}, {==})
    case 12n: ({==}, {==}, {==})
    case 13n: ({==}, {==}, {==})
    case 14n: ({==}, {==}, {==})
    case 15n: ({==}, {==}, {==})
    case 16n+ +k: Empty.absurd(digit(nibble(16n+k), 16n+k), N.lt_zero(k)(h))

def unhex(s: String) -> Hash:
  match s:
    case SCon{a, SCon{b, t}}: Nat.add(Nat.mul(value(a), 16n), value(b)) <> unhex(t)
    case _: []

def clean(+s: String) -> Type:
  {R.all(+c => Char.is_digit(c) || String.contains("abcdef", SCon{c, ""}), s) == True{} : Bool} & {LP.word(':', s) == True{} : Bool}

def push(+x: Char, +s: String, ok: {Bool.or(Char.is_digit(x), String.contains("abcdef", SCon{x, ""})) == True{} : Bool},
  safe: {Char.is_eq(x, ':') == False{} : Bool}, h: clean(s)) -> clean(SCon{x, s}):
  (digits, word) = h
  (B.and_eq_true(Bool.or(Char.is_digit(x), String.contains("abcdef", SCon{x, ""})), R.all(+c => Char.is_digit(c) || String.contains("abcdef", SCon{c, ""}), s), ok, digits),
   B.and_eq_true(Bool.not(Char.is_eq(x, ':')), LP.word(':', s), Equal.cong(Bool, Bool, Bool.not, Char.is_eq(x, ':'), False{}, safe), word))

def encoded(+s: String, +xs: Hash) -> Type:
  {unhex(s) == xs : Hash} & {String.length(s) == Nat.double(List.length(&2, Nat, xs)) : Nat} & clean(s)

def prepend(+a: Char, +b: Char, +s: String, +x: Nat, +xs: Hash,
  hi: digit(a, Nat.div(x, 16n)), lo: digit(b, Nat.mod(x, 16n)), h: encoded(s, xs)) -> encoded(SCon{a, SCon{b, s}}, x <> xs):
  (ea, da, sa) = hi
  (eb, db, sb) = lo
  (back, size, tail) = h
  ((%back : {Nat.add(Nat.mul(value(a), 16n), value(b)) <> unhex(s) == x <> _ : Hash}
    %N.div_mod_eq(x, 15n) : {Nat.add(Nat.mul(value(a), 16n), value(b)) <> unhex(s) == _ <> unhex(s) : Hash}
    %ea : {Nat.add(Nat.mul(value(a), 16n), value(b)) <> unhex(s) == Nat.add(Nat.mul(_, 16n), Nat.mod(x, 16n)) <> unhex(s) : Hash}
    %eb : {Nat.add(Nat.mul(value(a), 16n), value(b)) <> unhex(s) == Nat.add(Nat.mul(value(a), 16n), _) <> unhex(s) : Hash}
    {==}), Equal.cong(Nat, Nat, n => 2n+n, String.length(s), Nat.double(List.length(&2, Nat, xs)), size),
   push(a, SCon{b, s}, da, sa, push(b, s, db, sb, tail)))

def high(+x: Nat, h: N.lt(x, 256n)) -> N.lt(Nat.div(x, 16n), 16n):
  N.lt_of_not_le(16n, Nat.div(x, 16n),
    (%N.le_div_iff_mul_le_sym(16n, x, 15n) : {_ == False{} : Bool}
     N.not_le_of_lt(x, 256n, h)))

def render(+xs: Hash, h: octets(xs)) -> encoded(P.hex(xs), xs):
  match xs:
    case Nil{}: ({==}, {==}, {==}, {==})
    case +x <> +t:
      (small, rest) = h
      +a = Nat.div(x, 16n)
      +b = Nat.mod(x, 16n)
      %Equal.sym(Nat & Nat, Nat.divmod(x, 16n), (a, b), D.pair(Nat.divmod(x, 16n))) : encoded(P.hex_pair(_, P.hex(t)), x <> t)
      prepend(nibble(a), nibble(b), P.hex(t), x, t, alphabet(a, high(x, small)), alphabet(b, N.mod_lt(x, 15n)), render(t, rest))

def index(m: Maybe<&2, U32>) -> Nat:
  match m:
    case None{}: 0n
    case Some{x}: U32.to_nat(x)

def parse(parts: L.Points) -> Tx.OutPoint:
  match parts:
    case [hash, vout]: Tx.OutPoint{List.reverse(&2, Nat, unhex(hash)), index(U32.read(vout))}
    case _: Tx.OutPoint{[], 0n}

def certificate(+s: String, h: Hash, i: Nat) -> Type:
  {parse(String.split(s, ':')) == Tx.OutPoint{h, i} : Tx.OutPoint} &
  {L.outpoint(String.split(s, ':')) == True{} : Bool} & {String.is_lt("", s) == True{} : Bool}

def nonempty(s: String, +t: String) -> {String.is_lt("", s ++ (":" ++ t)) == True{} : Bool}:
  match s:
    case SNil{}: {==}
    case SCon{Chr{_}, _}: {==}

def check(+s: String, +t: String, +h: Hash, +i: Nat, size: {List.length(&2, Nat, h) == 32n : Nat}, fit: N.lt(i, W.pow2(32n)),
  enc: encoded(s, List.reverse(&2, Nat, h)), dec: V.result(t, "", i)) -> certificate(s ++ (":" ++ t), h, i):
  (back, len, digits, safe) = enc
  (decimal, word, read) = dec
  +rs = List.reverse(&2, Nat, h)
  +length = Equal.trans(Nat, List.length(&2, Nat, rs), List.length(&2, Nat, h), 32n, M.length_reverse(&2, Nat, h), size)
  +width = Equal.trans(Nat, String.length(s), Nat.double(List.length(&2, Nat, rs)), 64n, len,
    Equal.cong(Nat, Nat, Nat.double, List.length(&2, Nat, rs), 32n, length))
  +hex = B.and_eq_true(Nat.is_eq(String.length(s), 64n), R.all(+c => Char.is_digit(c) || String.contains("abcdef", SCon{c, ""}), s),
    Equal.cong(Nat, Bool, n => Nat.is_eq(n, 64n), String.length(s), 64n, width), digits)
  +split = LP.split(':', {==}, s, t, [t], safe, LP.final_word(':', t, word))
  +fields : L.Points = [s, t]
  +full = s ++ (":" ++ t)
  +parts = String.split(full, ':')
  +e = Equal.sym(L.Points, parts, fields, split)
  +r = Equal.sym(Maybe<&2, U32>, U32.read(t), Some{U32.from_nat(i)}, read)
  ((%e : {parse(_) == Tx.OutPoint{h, i} : Tx.OutPoint}
    %r : {Tx.OutPoint{List.reverse(&2, Nat, unhex(s)), index(_)} == Tx.OutPoint{h, i} : Tx.OutPoint}
    %Equal.sym(Hash, unhex(s), rs, back) : {Tx.OutPoint{List.reverse(&2, Nat, _), U32.to_nat(U32.from_nat(i))} == Tx.OutPoint{h, i} : Tx.OutPoint}
    %M.reverse_reverse(&2, Nat, h) : {Tx.OutPoint{List.reverse(&2, Nat, rs), U32.to_nat(U32.from_nat(i))} == Tx.OutPoint{_, i} : Tx.OutPoint}
    %W.u32_to_from_nat(i, fit) : {Tx.OutPoint{List.reverse(&2, Nat, rs), U32.to_nat(U32.from_nat(i))} == Tx.OutPoint{List.reverse(&2, Nat, rs), _} : Tx.OutPoint}
    {==}),
   (%e : {L.outpoint(_) == True{} : Bool}
    %r : {R.hex(s, 64n) && R.decimal_text(t) && Maybe.is_some(&2, U32, _) == True{} : Bool}
    %Equal.sym(Bool, R.hex(s, 64n), True{}, hex) : {_ && R.decimal_text(t) && True{} == True{} : Bool}
    %Equal.sym(Bool, R.decimal_text(t), True{}, decimal) : {True{} && _ && True{} == True{} : Bool}
    {==}), nonempty(s, t))

def encode(+h: Hash, +i: Nat, ok: valid(h, i)) -> certificate(P.text(h, i), h, i):
  (size, bytes, +fit) = ok
  check(P.hex(List.reverse(&2, Nat, h)), Nat.show(i), h, i, size, fit, render(List.reverse(&2, Nat, h), bytes), V.decimal(i, fit))

def decode(+h: Hash, +i: Nat, c: certificate(P.text(h, i), h, i)) ->
  {parse(String.split(P.text(h, i), ':')) == Tx.OutPoint{h, i} : Tx.OutPoint}:
  (e, _, _) = c
  e

def point(p: Tx.OutPoint) -> String:
  Tx.OutPoint{h, i} = p
  P.text(h, i)

law text_injective:
  for +a: Hash
  for +i: Nat
  for +b: Hash
  for +j: Nat
  for ha: valid(a, i)
  for hb: valid(b, j)
  ({P.text(a, i) == P.text(b, j) : String} -> {Tx.OutPoint{a, i} == Tx.OutPoint{b, j} : Tx.OutPoint}) &
  ({Tx.OutPoint{a, i} == Tx.OutPoint{b, j} : Tx.OutPoint} -> {P.text(a, i) == P.text(b, j) : String})

def text_injective(a, i, b, j, ha, hb):
  (eq =>
    %decode(a, i, encode(a, i, ha)) : {_ == Tx.OutPoint{b, j} : Tx.OutPoint}
    %Equal.sym(String, P.text(a, i), P.text(b, j), eq) : {parse(String.split(_, ':')) == Tx.OutPoint{b, j} : Tx.OutPoint}
    decode(b, j, encode(b, j, hb)),
   eq => Equal.cong(Tx.OutPoint, String, point, Tx.OutPoint{a, i}, Tx.OutPoint{b, j}, eq))
