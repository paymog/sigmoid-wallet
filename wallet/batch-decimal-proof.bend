import Base
import ./batch.bend as C
import ./evm-batch.bend as M
import ./scale.bend as Scale
import ./units-proof.bend as U
import ../amount.bend as Amount
import ../amount-math.bend as A
import ../amount-word.bend as W
import ../amount-proof.bend as D
import ../amount-display-proof.bend as Display
import ../evm/wire.bend as Wire
import ../spend/quote-proof.bend as Q
import ../spend/rules.bend as Rules
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N

def Number() -> Data: Maybe<&2, Nat>

def decimal(+places: Nat, whole: String, +fraction: String, result: Number) -> Type:
  match result:
    case None{}: Unit
    case Some{+v}:
      N.lt(0n, v) & N.le(String.length(fraction), places) &
      {U.multiply(Nat.sub(places, String.length(fraction)), D.value(whole ++ fraction)) == Some{v} : Number}

def rejected(result: Number) -> Type:
  match result:
    case None{}: Unit
    case Some{_}: Empty

def exact(parts: C.Lines, places: Nat, result: Number) -> Type:
  match parts:
    case [w]: decimal(places, w, "", result)
    case [w, SCon{c, rest}]: decimal(places, w, SCon{c, rest}, result)
    case _: rejected(result)

# Zero previously survived the SOL reader; one extra digit cannot be silently rounded.
law decimal_exact:
  for +parts: C.Lines
  exact(parts, 18n, Maybe.map(&2, A.Octets, Nat, xs => A.big(xs, 256n, 0n), M.wei(parts))) &
  exact(parts, 9n, Maybe.map(&2, Int.U64, Nat, Int.U64.to_nat, C.lamports(parts)))

def positive(+v: Nat, h: {Nat.is_eq(v, 0n) == False{} : Bool}) -> N.lt(0n, v):
  match v:
    case 0n: Equal.sym(Bool, True{}, False{}, h)
    case 1n+_: {==}

def display(+n: Nat, +w: Word(W.width(n)), proof: {A.big(W.octets(n, w, []), 256n, 0n) == Word.to_nat(W.width(n), w) : Nat} & A.bounded(W.octets(n, w, []), 256n)) ->
  {D.value(Amount.decimal(W.octets(n, w, []))) == Some{Word.to_nat(W.width(n), w)} : Number}:
  (eq, valid) = proof
  %eq : {D.value(Amount.decimal(W.octets(n, w, []))) == Some{_} : Number}
  D.decimal(W.octets(n, w, []), valid)

def value(+n: Nat, result: Maybe<&2, Word(W.width(n))>) -> Number:
  Maybe.map(&2, Word(W.width(n)), Nat, w => Word.to_nat(W.width(n), w), result)

def verified(+canonical: Bool, +zero: Bool, +same: Bool, +n: Nat, +w: Word(W.width(n)), +p: Nat, +a: String, +f: String, +s: String,
    small: N.le(String.length(f), p), scaled: {D.value(s) == U.multiply(Nat.sub(p, String.length(f)), D.value(a ++ f)) : Number},
    z: {Int.Int.is_zero(W.width(n), w) == zero : Bool}, e: {String.eq(Amount.decimal(W.octets(n, w, [])), s) == same : Bool}) ->
  decimal(p, a, f, value(n, Bool.pick(Maybe<&2, Word(W.width(n))>, canonical && Bool.not(zero) && same, Some{w}, None{}))):
  match canonical zero same:
    case False{} _ _: Unit{}
    case True{} True{} _: Unit{}
    case True{} False{} False{}: Unit{}
    case True{} False{} True{}:
      +v = Word.to_nat(W.width(n), w)
      pos = positive(v, (%Q.word_zero_test(W.width(n), w) : {_ == False{} : Bool}; z))
      text = S.eq_of_eq_true(Amount.decimal(W.octets(n, w, [])), s, e)
      (pos, small, (%scaled : {_ == Some{v} : Number}; %text : {D.value(_) == Some{v} : Number}; display(n, w, Display.octets(n, w, [], Unit{}))))

def read(+n: Nat, +p: Nat, +a: String, +f: String, +s: String, +m: Maybe<&2, Word(W.width(n))>,
    small: N.le(String.length(f), p), scaled: {D.value(s) == U.multiply(Nat.sub(p, String.length(f)), D.value(a ++ f)) : Number}) ->
  decimal(p, a, f, value(n, Maybe.bind(&2, Word(W.width(n)), Word(W.width(n)), m, +w =>
    Bool.pick(Maybe<&2, Word(W.width(n))>, Rules.decimal_text(a) && Bool.not(Int.Int.is_zero(W.width(n), w)) && String.eq(Amount.decimal(W.octets(n, w, [])), s), Some{w}, None{})))):
  match m:
    case None{}: Unit{}
    case Some{+w}:
      verified(Rules.decimal_text(a), Int.Int.is_zero(W.width(n), w), String.eq(Amount.decimal(W.octets(n, w, [])), s), n, w, p, a, f, s, small, scaled, {==}, {==})

def converted(+n: Nat, +p: Nat, +a: String, +f: String, +m: Maybe<&2, String>, small: N.le(String.length(f), p), scaled: U.exact(a, f, Nat.sub(p, String.length(f)), m)) ->
  decimal(p, a, f, value(n, C.units(n, Rules.decimal_text(a), m))):
  match m:
    case None{}: Unit{}
    case Some{+s}: read(n, p, a, f, s, Int.Int.read(W.width(n), False{}, 10, s), small, scaled)

def bounded(+ok: Bool, +n: Nat, +p: Nat, +a: String, +f: String, h: {Nat.is_le(String.length(f), p) == ok : Bool}) ->
  decimal(p, a, f, value(n, C.units(n, Rules.decimal_text(a), Scale.scaled(p, a, f)))):
  match ok:
    case False{}:
      %Equal.sym(Maybe<&2, String>, Scale.scaled(p, a, f), None{}, U.no_rounding(p, a, f, h)) : decimal(p, a, f, value(n, C.units(n, Rules.decimal_text(a), _)))
      Unit{}
    case True{}: converted(n, p, a, f, Scale.scaled(p, a, f), h, U.scaled_value(p, a, f))

def shared(+parts: C.Lines, +p: Nat, +n: Nat) -> exact(parts, p, value(n, C.scaled(n, p, parts))):
  match parts:
    case Nil{}: Unit{}
    case [+w]: bounded(True{}, n, p, w, "", N.zero_le(p))
    case [_, ""]: Unit{}
    case [+w, SCon{+c, +tail}]: bounded(Nat.is_le(String.length(SCon{c, tail}), p), n, p, w, SCon{c, tail}, {==})
    case _ <> _ <> _ <> _: Unit{}

def trim(+xs: A.Octets) -> {A.big(Wire.trim_zero(xs), 256n, 0n) == A.big(xs, 256n, 0n) : Nat}:
  match xs:
    case Nil{}: {==}
    case 0n <> +tail: trim(tail)
    case Con{1n+_, _}: {==}

def bytes(+n: Nat, +words: Maybe<&2, Word(W.width(n))>) ->
  {value(n, words) == Maybe.map(&2, A.Octets, Nat, xs => A.big(xs, 256n, 0n), Maybe.map(&2, Word(W.width(n)), A.Octets, w => Wire.trim_zero(W.octets(n, w, [])), words)) : Number}:
  match words:
    case None{}: {==}
    case Some{+w}:
      eq = Pair.fst({A.big(W.octets(n, w, []), 256n, 0n) == Word.to_nat(W.width(n), w) : Nat}, A.bounded(W.octets(n, w, []), 256n), Display.octets(n, w, [], Unit{}))
      %eq : {Some{_} == Some{A.big(Wire.trim_zero(W.octets(n, w, [])), 256n, 0n)} : Number}
      %trim(W.octets(n, w, [])) : {Some{_} == Some{A.big(Wire.trim_zero(W.octets(n, w, [])), 256n, 0n)} : Number}
      {==}

def sol(+words: Maybe<&2, Word(64n)>) ->
  {value(8n, words) == Maybe.map(&2, Int.U64, Nat, Int.U64.to_nat, Maybe.map(&2, Word(64n), Int.U64, w => Int.U64{w}, words)) : Number}:
  match words:
    case None{}: {==}
    case Some{_}: {==}

def decimal_exact(parts):
  (%bytes(32n, C.scaled(32n, 18n, parts)) : exact(parts, 18n, _); shared(parts, 18n, 32n),
   %sol(C.scaled(8n, 9n, parts)) : exact(parts, 9n, _); shared(parts, 9n, 8n))
