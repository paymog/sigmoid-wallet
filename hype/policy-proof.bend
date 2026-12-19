import Base
import ./intent.bend as I
import ./amount.bend as A
import ./budget-proof.bend as Budget
import ./policy.bend as P
import ../amount-word-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as N
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

def network(mainnet: Bool) -> String:
  match mainnet:
    case True{}:
      "hype:mainnet"
    case False{}:
      "hype:testnet"

def expected(+net: Bool, signer: String, dest: String, w: Word(64n)) -> F.Facts:
  asset = Bool.pick(String, net, "hype:mainnet:spot:0d01dc56dcaaca66ad901c959b4011ec", "hype:testnet:spot:7317beb7cceed72ef0b346074cc8e7ab")
  F.Facts{network(net), signer, R.Transfer{}, asset, [F.Payment{dest, P.units(Int.U64{w})}], Word.zero(256n)}

def decoded(+text: String, +w: Word(64n), scaled: {Budget.scaled(String.split(text, '.')) == Some{Int.U64{w}} : Maybe<&2, Int.U64>}) ->
  {A.decode(text) == Some{Int.U64{w}} : Maybe<&2, Int.U64>}:
  Equal.trans(Maybe<&2, Int.U64>, A.decode(text), Budget.scaled(String.split(text, '.')), Some{Int.U64{w}}, Budget.decimal(String.split(text, '.')), scaled)

def exact(+net: Bool, +signer: String, +dest: String, +w: Word(64n)) ->
  {P.facts(net, signer, dest, Int.U64{w}) == expected(net, signer, dest, w) : F.Facts}:
  match net:
    case True{}:
      {==}
    case False{}:
      {==}

def admit(-T: Type, +net: Bool, +signer: String, +dest: String, +w: Word(64n), positive: {Int.U64.is_zero(Int.U64{w}) == False{} : Bool},
    -reject: String -> T, -next: F.Facts -> T) ->
  {P.payment(T, Some{Int.U64{w}}, net, signer, dest, reject, next) == next(expected(net, signer, dest, w)) : T}:
  %Equal.sym(Bool, Int.U64.is_zero(Int.U64{w}), False{}, positive) :
    {Bool.pick(Unit -> T, _, _ => reject("HYPE amount must be positive"), _ => next(P.facts(net, signer, dest, Int.U64{w})))(Unit{}) == next(expected(net, signer, dest, w)) : T}
  %exact(net, signer, dest, w) : {next(P.facts(net, signer, dest, Int.U64{w})) == next(_) : T}
  {==}

law spot_policy:
  for -T: Type
  for +net: Bool
  for +signer: String
  for +dest: String
  for +text: String
  for +time: Int.U64
  for +w: Word(64n)
  for scaled: {Budget.scaled(String.split(text, '.')) == Some{Int.U64{w}} : Maybe<&2, Int.U64>}
  for positive: {Int.U64.is_zero(Int.U64{w}) == False{} : Bool}
  for -reject: String -> T
  for -gate: F.Facts -> (Unit -> T) -> T
  for -provider: I.Preimage -> (String -> String -> Nat -> T) -> T
  for -emit: String -> T
  {Word.to_nat(256n, P.units(Int.U64{w})) == Word.to_nat(64n, w) : Nat} &
  {P.route(T, I.SpotSend{net, dest, text, time}, signer, reject, gate, provider, emit) ==
    gate(expected(net, signer, dest, w))(_ => provider(I.signing(I.SpotSend{net, dest, text, time}),
      r => s => v => emit(I.request(I.SpotSend{net, dest, text, time}, r, s, v)))) : T}

def spot_policy(T, net, signer, dest, text, time, w, scaled, positive, reject, gate, provider, emit):
  +a : I.Action = I.SpotSend{net, dest, text, time}
  (Equal.trans(Nat, Word.to_nat(256n, P.units(Int.U64{w})), Nat.add(Word.to_nat(64n, w), 0n), Word.to_nat(64n, w),
     W.join.scaled(64n, 192n, w, Word.zero(192n)), N.add_zero(Word.to_nat(64n, w))),
   %Equal.sym(Maybe<&2, Int.U64>, A.decode(text), Some{Int.U64{w}}, decoded(text, w, scaled)) :
     {P.payment(T, _, net, signer, dest, reject, f => gate(f)(_ => I.exchange(T, a, provider, emit))) ==
       gate(expected(net, signer, dest, w))(_ => I.exchange(T, a, provider, emit)) : T}
   admit(T, net, signer, dest, w, positive, reject, f => gate(f)(_ => I.exchange(T, a, provider, emit))))

def chars(xs: List<&2, Nat>) -> String:
  match xs:
    case Nil{}:
      ""
    case c <> rest:
      SCon{Chr{U32.from_nat(c)}, chars(rest)}

def recover_text(+s: String) -> {chars(I.ascii(s)) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +rest}:
      %Lemmas.u32_from_to_nat(c) : {chars(I.ascii(s)) == SCon{Chr{_}, rest} : String}
      %recover_text(rest) : {chars(I.ascii(s)) == SCon{Chr{U32.from_nat(U32.to_nat(c))}, _} : String}
      {==}

def observe(net: Bool, signer: String, dest: String, text: String) -> Maybe<&2, F.Facts>:
  P.payment(Maybe<&2, F.Facts>, A.decode(text), net, signer, dest, _ => None{}, f => Some{f})

# This projection only needs to invert preimages emitted by I.signing.
def recover(input: I.Preimage, signer: String) -> Maybe<&2, F.Facts>:
  match input:
    case I.Raw{_, I.Hashed{_, I.Hashed{I.Hashed{_, I.Hashed{I.Raw{c <> _, _}, I.Hashed{I.Raw{dest, _}, I.Hashed{_, I.Hashed{I.Raw{text, _}, _}}}}}, _}}}:
      observe(Nat.is_eq(c, 77n), signer, chars(dest), chars(text))
    case _:
      None{}

def fields(+net: Bool, +signer: String, +dest: String, +text: String, +time: Int.U64) ->
  {recover(I.signing(I.SpotSend{net, dest, text, time}), signer) == observe(net, signer, chars(I.ascii(dest)), chars(I.ascii(text))) : Maybe<&2, F.Facts>}:
  match net:
    case True{}:
      {==}
    case False{}:
      {==}

law recover_facts:
  for +net: Bool
  for +signer: String
  for +dest: String
  for +text: String
  for +time: Int.U64
  {recover(I.signing(I.SpotSend{net, dest, text, time}), signer) == observe(net, signer, dest, text) : Maybe<&2, F.Facts>}

def recover_facts(net, signer, dest, text, time):
  +a : I.Action = I.SpotSend{net, dest, text, time}
  %recover_text(dest) : {recover(I.signing(a), signer) == observe(net, signer, _, text) : Maybe<&2, F.Facts>}
  %recover_text(text) : {recover(I.signing(a), signer) == observe(net, signer, chars(I.ascii(dest)), _) : Maybe<&2, F.Facts>}
  fields(net, signer, dest, text, time)
