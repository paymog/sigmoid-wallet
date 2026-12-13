import Base
import ./intent.bend as Intent
import ./LAWS.bend as Laws
import bend-kit-int@0.2.0.0/int.bend as Int

def positive_binding(zero: Bool, dest: String, amount: String, time: Int.U64) -> {Laws.accepted(Intent.positive_time(zero, dest, amount, time)) == Bool.pick(Maybe<&2, Intent.Action>, zero, None{}, Some{Intent.SpotSend{dest, amount, time}}) : Maybe<&2, Intent.Action>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def wire_binding(parsed: Maybe<&2, Int.U64>, dest: String, amount: String) -> {Laws.accepted(Intent.checked_time(parsed, dest, amount)) == Laws.action_spec(parsed, dest, amount) : Maybe<&2, Intent.Action>}:
  match parsed:
    case None{}:
      {==}
    case Some{+time}:
      positive_binding(Int.U64.is_zero(time), dest, amount, time)

def ascii_agrees(s: String) -> {Intent.ascii(s) == Laws.codepoints(s) : List<&2, Nat>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      %ascii_agrees(t) : {U32.to_nat(c) <> Intent.ascii(t) == U32.to_nat(c) <> _ : List<&2, Nat>}
      {==}

def agreement(+a: Maybe<&2, Intent.Action>, +r: String, +s: String, +v: Nat) ->
  {Laws.observe(a, r, s, v) == Laws.expected(a, r, s, v) : Maybe<&2, Laws.Transcript>}:
  match a:
    case None{}:
      {==}
    case Some{Intent.SpotSend{+dest, +amount, +time}}:
      +display = Laws.display_spec(dest, amount, time)
      +json = Laws.exchange_spec(dest, amount, time, r, s, v)
      +transcript = Laws.observe(Some{Intent.SpotSend{dest, amount, time}}, r, s, v)
      %ascii_agrees(dest) : {transcript == Some{Laws.Exchange{display, Laws.signed_spec(Laws.message_words(_, Laws.codepoints(amount), time)), json}} : Maybe<&2, Laws.Transcript>}
      %ascii_agrees(amount) : {transcript == Some{Laws.Exchange{display, Laws.signed_spec(Laws.message_words(Intent.ascii(dest), _, time)), json}} : Maybe<&2, Laws.Transcript>}
      {==}

def Laws.spot_send_agreement(dest, amount, time, r, s, v):
  +parsed = Int.U64.read_radix(10, time)
  +result = Laws.action_spec(parsed, dest, amount)
  +e = wire_binding(parsed, dest, amount)
  %Equal.sym(Maybe<&2, Intent.Action>, Laws.accepted(Intent.from_wire(dest, amount, time)), result, e) :
    {Laws.observe(_, r, s, v) == Laws.expected(result, r, s, v) : Maybe<&2, Laws.Transcript>}
  agreement(result, r, s, v)
