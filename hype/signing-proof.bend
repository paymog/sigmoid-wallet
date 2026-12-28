import Base
import ../preimage.bend as Tree
import ./intent.bend as I
import ./address.bend as Address
import ./LAWS.bend as L
import ./PROOF.bend as Proof
import bend-kit-int@0.2.0.0/int.bend as Int

def from_destination(dest: Maybe<&2, String>, +net: Bool, +amount: String, +time: String) -> Maybe<&2, I.Action>:
  match dest:
    case None{}:
      None{}
    case Some{text}:
      L.action_spec(Int.U64.read_radix(10, time), net, text, amount)

def parse(dest: Maybe<&2, String>, +net: Bool, +amount: String, +time: String) ->
  {L.accepted(Address.action(dest, net, amount, time)) == from_destination(dest, net, amount, time) : Maybe<&2, I.Action>}:
  match dest:
    case None{}:
      {==}
    case Some{text}:
      Proof.wire_binding(Int.U64.read_radix(10, time), net, text, amount)

law parsed_action:
  for +net: Bool
  for +dest: String
  for +amount: String
  for +time: String
  {L.accepted(Address.prepare(net, dest, amount, time)) == from_destination(Address.destination(dest), net, amount, time) : Maybe<&2, I.Action>}

def parsed_action(net, dest, amount, time):
  parse(Address.destination(dest), net, amount, time)

def words(-A: Type, +net: Bool, +dest: String, +amount: String, +time: Int.U64, -provider: Tree.Preimage -> (String -> String -> Nat -> A) -> A, -emit: String -> A) ->
  {I.exchange(A, I.SpotSend{net, dest, amount, time}, I.signing(I.SpotSend{net, dest, amount, time}), provider, emit) ==
    provider(L.signed_spec(L.message_words(net, I.ascii(dest), I.ascii(amount), time)),
      r => s => v => emit(L.exchange_spec(net, dest, amount, time, r, s, v))) : A}:
  match net:
    case True{}:
      {==}
    case False{}:
      {==}

law signed_action:
  for -A: Type
  for +net: Bool
  for +dest: String
  for +amount: String
  for +time: Int.U64
  for -provider: Tree.Preimage -> (String -> String -> Nat -> A) -> A
  for -emit: String -> A
  {I.review(I.SpotSend{net, dest, amount, time}) == L.display_spec(net, dest, amount, time) : String} &
  {I.exchange(A, I.SpotSend{net, dest, amount, time}, I.signing(I.SpotSend{net, dest, amount, time}), provider, emit) ==
    provider(L.signed_spec(L.message_words(net, L.codepoints(dest), L.codepoints(amount), time)),
      r => s => v => emit(L.exchange_spec(net, dest, amount, time, r, s, v))) : A}

def signed_action(A, net, dest, amount, time, provider, emit):
  +a : I.Action = I.SpotSend{net, dest, amount, time}
  (Proof.displayed(net, dest, amount, time),
   %Proof.ascii_agrees(dest) : {I.exchange(A, a, I.signing(a), provider, emit) == provider(L.signed_spec(L.message_words(net, _, L.codepoints(amount), time)), r => s => v => emit(L.exchange_spec(net, dest, amount, time, r, s, v))) : A}
   %Proof.ascii_agrees(amount) : {I.exchange(A, a, I.signing(a), provider, emit) == provider(L.signed_spec(L.message_words(net, I.ascii(dest), _, time)), r => s => v => emit(L.exchange_spec(net, dest, amount, time, r, s, v))) : A}
   words(A, net, dest, amount, time, provider, emit))
