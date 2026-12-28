import Base
import ../preimage.bend as Tree
import ./intent.bend as I
import ./amount.bend as A
import ./budget-proof.bend as Budget
import ./policy.bend as P
import ./address.bend as Address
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

def claim(+net: Bool, signer: String, accepted: P.Accepted) -> Type:
  &dest: String -> &amount: String -> &time: Int.U64 -> &w: Word(64n) ->
    {Budget.scaled(String.split(amount, '.')) == Some{Int.U64{w}} : Maybe<&2, Int.U64>} &
    {Int.U64.is_zero(Int.U64{w}) == False{} : Bool} &
    {Word.to_nat(256n, P.units(Int.U64{w})) == Word.to_nat(64n, w) : Nat} &
    {accepted == P.Accepted{I.SpotSend{net, dest, amount, time}, expected(net, signer, dest, w),
      I.signing(I.SpotSend{net, dest, amount, time})} : P.Accepted}

def ok(net: Bool, signer: String, result: P.Decision) -> Type:
  match result:
    case Fail{_}: Unit
    case Done{a}: claim(net, signer, a)

def exact(+net: Bool, +signer: String, +dest: String, +w: Word(64n)) ->
  {P.facts(net, signer, dest, Int.U64{w}) == expected(net, signer, dest, w) : F.Facts}:
  match net:
    case True{}: {==}
    case False{}: {==}

def positive(+zero: Bool, +net: Bool, +signer: String, +dest: String, +amount: String, +time: Int.U64, +w: Word(64n),
    scaled: {Budget.scaled(String.split(amount, '.')) == Some{Int.U64{w}} : Maybe<&2, Int.U64>},
    test: {Int.U64.is_zero(Int.U64{w}) == zero : Bool}) ->
  ok(net, signer, Bool.pick(Unit -> P.Decision, zero, _ => Fail{"HYPE amount must be positive"},
    _ => Done{P.Accepted{I.SpotSend{net, dest, amount, time}, P.facts(net, signer, dest, Int.U64{w}), I.signing(I.SpotSend{net, dest, amount, time})}})(Unit{})):
  match zero:
    case True{}: Unit{}
    case False{}:
      +a : I.Action = I.SpotSend{net, dest, amount, time}
      (dest, (amount, (time, (w, (scaled, (test, (
        Equal.trans(Nat, Word.to_nat(256n, P.units(Int.U64{w})), Nat.add(Word.to_nat(64n, w), 0n), Word.to_nat(64n, w),
          W.join.scaled(64n, 192n, w, Word.zero(192n)), N.add_zero(Word.to_nat(64n, w))),
        %exact(net, signer, dest, w) : {P.Accepted{a, P.facts(net, signer, dest, Int.U64{w}), I.signing(a)} == P.Accepted{a, _, I.signing(a)} : P.Accepted}
        {==})))))))

def payment(+parsed: Maybe<&2, Int.U64>, +net: Bool, +signer: String, +dest: String, +amount: String, +time: Int.U64,
    scaled: {Budget.scaled(String.split(amount, '.')) == parsed : Maybe<&2, Int.U64>}) ->
  ok(net, signer, P.payment(P.Decision, parsed, net, signer, dest, error => Fail{error},
    f => Done{P.Accepted{I.SpotSend{net, dest, amount, time}, f, I.signing(I.SpotSend{net, dest, amount, time})}})):
  match parsed:
    case None{}: Unit{}
    case Some{Int.U64{+w}}:
      positive(Int.U64.is_zero(Int.U64{w}), net, signer, dest, amount, time, w, scaled, {==})

def timestamp(zero: Bool, +net: Bool, +signer: String, +dest: String, +amount: String, +time: Int.U64) ->
  ok(net, signer, P.prepared(I.positive_time(zero, net, dest, amount, time), signer)):
  match zero:
    case True{}: Unit{}
    case False{}:
      payment(A.decode(amount), net, signer, dest, amount, time,
        Equal.sym(Maybe<&2, Int.U64>, A.decode(amount), Budget.scaled(String.split(amount, '.')), Budget.decimal(String.split(amount, '.'))))

def timed(parsed: Maybe<&2, Int.U64>, +net: Bool, +signer: String, dest: String, amount: String) ->
  ok(net, signer, P.prepared(I.checked_time(parsed, net, dest, amount), signer)):
  match parsed:
    case None{}: Unit{}
    case Some{+time}: timestamp(Int.U64.is_zero(time), net, signer, dest, amount, time)

def action(dest: Maybe<&2, String>, +net: Bool, +signer: String, amount: String, time: String) ->
  ok(net, signer, P.prepared(Address.action(dest, net, amount, time), signer)):
  match dest:
    case None{}: Unit{}
    case Some{text}: timed(Int.U64.read(time), net, signer, text, amount)

def admitted(result: Result<&2, &2, String, P.Fields>, +net: Bool, +signer: String) ->
  ok(net, signer, P.parse(result, net, signer)):
  match result:
    case Fail{_}: Unit{}
    case Done{P.Fields{dest, amount, time}}:
      action(Address.destination(dest), net, signer, amount, time)

law decided_spot:
  for +net: Bool
  for +signer: String
  for text: String
  for a: P.Accepted
  for success: {P.decide(net, signer, text) == Done{a} : P.Decision}
  claim(net, signer, a)

def decided_spot(net, signer, text, a, success):
  %success : ok(net, signer, _)
  admitted(P.admission(net, text), net, signer)

law spot_policy:
  for -T: Type
  for +a: I.Action
  for +facts: F.Facts
  for +parts: Tree.Preimage
  for -gate: I.Action -> F.Facts -> (Unit -> T) -> T
  for -provider: Tree.Preimage -> (String -> String -> Nat -> T) -> T
  for -emit: String -> T
  {P.route(T, P.Accepted{a, facts, parts}, gate, provider, emit) ==
    gate(a)(facts)(_ => provider(parts, r => s => v => emit(I.request(a, r, s, v)))) : T}

def spot_policy(T, a, facts, parts, gate, provider, emit):
  {==}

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
def recover(input: Tree.Preimage, signer: String) -> Maybe<&2, F.Facts>:
  match input:
    case Tree.Raw{_, Tree.Hashed{_, Tree.Hashed{Tree.Hashed{_, Tree.Hashed{Tree.Raw{c <> _, _}, Tree.Hashed{Tree.Raw{dest, _}, Tree.Hashed{_, Tree.Hashed{Tree.Raw{text, _}, _}}}}}, _}}}:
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
