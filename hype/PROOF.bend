import Base
import ./intent.bend as Intent
import ./LAWS.bend as Laws
import bend-kit-int@0.2.0.0/int.bend as Int

def positive_binding(zero: Bool, mainnet: Bool, dest: String, amount: String, time: Int.U64) -> {Laws.accepted(Intent.positive_time(zero, mainnet, dest, amount, time)) == Bool.pick(Maybe<&2, Intent.Action>, zero, None{}, Some{Intent.SpotSend{mainnet, dest, amount, time}}) : Maybe<&2, Intent.Action>}:
  match zero:
    case True{}:
      {==}
    case False{}:
      {==}

def wire_binding(parsed: Maybe<&2, Int.U64>, mainnet: Bool, dest: String, amount: String) -> {Laws.accepted(Intent.checked_time(parsed, mainnet, dest, amount)) == Laws.action_spec(parsed, mainnet, dest, amount) : Maybe<&2, Intent.Action>}:
  match parsed:
    case None{}:
      {==}
    case Some{+time}:
      positive_binding(Int.U64.is_zero(time), mainnet, dest, amount, time)

def ascii_agrees(s: String) -> {Intent.ascii(s) == Laws.codepoints(s) : List<&2, Nat>}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{c}, t}:
      %ascii_agrees(t) : {U32.to_nat(c) <> Intent.ascii(t) == U32.to_nat(c) <> _ : List<&2, Nat>}
      {==}

def displayed(+mainnet: Bool, +text: String, +amount: String, +time: Int.U64) ->
  {Intent.review(Intent.SpotSend{mainnet, text, amount, time}) == Laws.display_spec(mainnet, text, amount, time) : String}:
  match mainnet:
    case True{}:
      {==}
    case False{}:
      {==}

def agreement_words(+mainnet: Bool, +dest: String, +amount: String, +time: Int.U64, +r: String, +s: String, +v: Nat) ->
  {Laws.observe(Some{Intent.SpotSend{mainnet, dest, amount, time}}, r, s, v) ==
    Some{Laws.Exchange{Laws.scope_spec(mainnet), Laws.display_spec(mainnet, dest, amount, time),
      Laws.signed_spec(Laws.message_words(mainnet, Intent.ascii(dest), Intent.ascii(amount), time)),
      Laws.exchange_spec(mainnet, dest, amount, time, r, s, v)}} : Maybe<&2, Laws.Transcript>}:
  match mainnet:
    case True{}:
      {==}
    case False{}:
      {==}

def agreement(+a: Maybe<&2, Intent.Action>, +r: String, +s: String, +v: Nat) ->
  {Laws.observe(a, r, s, v) == Laws.expected(a, r, s, v) : Maybe<&2, Laws.Transcript>}:
  match a:
    case None{}:
      {==}
    case Some{Intent.SpotSend{+mainnet, +dest, +amount, +time}}:
      +scope = Laws.scope_spec(mainnet)
      +display = Laws.display_spec(mainnet, dest, amount, time)
      +json = Laws.exchange_spec(mainnet, dest, amount, time, r, s, v)
      +transcript = Laws.observe(Some{Intent.SpotSend{mainnet, dest, amount, time}}, r, s, v)
      %ascii_agrees(dest) : {transcript == Some{Laws.Exchange{scope, display, Laws.signed_spec(Laws.message_words(mainnet, _, Laws.codepoints(amount), time)), json}} : Maybe<&2, Laws.Transcript>}
      %ascii_agrees(amount) : {transcript == Some{Laws.Exchange{scope, display, Laws.signed_spec(Laws.message_words(mainnet, Intent.ascii(dest), _, time)), json}} : Maybe<&2, Laws.Transcript>}
      agreement_words(mainnet, dest, amount, time, r, s, v)

def Laws.spot_send_agreement(mainnet, dest, amount, time, r, s, v):
  +parsed = Int.U64.read_radix(10, time)
  +result = Laws.action_spec(parsed, mainnet, dest, amount)
  +e = wire_binding(parsed, mainnet, dest, amount)
  %Equal.sym(Maybe<&2, Intent.Action>, Laws.accepted(Intent.from_wire(mainnet, dest, amount, time)), result, e) :
    {Laws.observe(_, r, s, v) == Laws.expected(result, r, s, v) : Maybe<&2, Laws.Transcript>}
  agreement(result, r, s, v)
