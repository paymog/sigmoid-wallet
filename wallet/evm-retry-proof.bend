import Base
import ./evm-retry.bend as R
import ./evm-auth.bend as A
import ./evm-auth-proof.bend as Auth
import ../evm/intent.bend as I
import ../evm/wire.bend as W
import ../decoding.bend as D
import bend-mathlib@0.8.0.0/string.bend as Str

type Command is Data:
  Command{submit: Bool, observation: R.Observation}

def Posts() -> Data:
  List<&2, R.Saved>

def emit(decision: R.Decision, rest: Posts) -> Posts:
  match decision:
    case R.Report{_}:
      rest
    case R.Post{saved}:
      saved <> rest

def posts(xs: List<&2, Command>, +saved: R.Saved) -> Posts:
  match xs:
    case Nil{}:
      []
    case Con{Command{submit, observation}, tail}:
      emit(R.decide(observation, submit, saved), posts(tail, saved))

def expected(xs: List<&2, Command>, +nonce: String, +saved: R.Saved) -> Posts:
  match xs:
    case Nil{}:
      []
    case Con{Command{True{}, R.Missing{current}}, tail}:
      +rest = expected(tail, nonce, saved)
      Bool.pick(Posts, String.eq(current, nonce), saved <> rest, rest)
    case Con{_, tail}:
      expected(tail, nonce, saved)

def absent(+free: Bool, +submit: Bool, +saved: R.Saved, +rest: Posts) ->
  {emit(Bool.pick(R.Decision, free, Bool.pick(R.Decision, submit, R.Post{saved}, R.Report{"missing"}), R.Report{"nonce conflict"}), rest) ==
   Bool.pick(Posts, submit, Bool.pick(Posts, free, saved <> rest, rest), rest) : Posts}:
  match free submit:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

law retries:
  for +xs: List<&2, Command>
  for +sender: String
  for +nonce: String
  for +hash: String
  for +raw: String
  {posts(xs, R.Saved{sender, nonce, hash, raw}) == expected(xs, nonce, R.Saved{sender, nonce, hash, raw}) : Posts}

def retries(xs, sender, nonce, hash, raw):
  match xs:
    case Nil{}:
      {==}
    case Con{Command{False{}, R.Missing{current}}, +tail}:
      +saved : R.Saved = R.Saved{sender, nonce, hash, raw}
      %retries(tail, sender, nonce, hash, raw) : {emit(R.decide(R.Missing{current}, False{}, saved), posts(tail, saved)) == _ : Posts}
      absent(String.eq(current, nonce), False{}, saved, posts(tail, saved))
    case Con{Command{True{}, R.Missing{+current}}, +tail}:
      +saved : R.Saved = R.Saved{sender, nonce, hash, raw}
      %absent(String.eq(current, nonce), True{}, saved, expected(tail, nonce, saved)) : {emit(R.decide(R.Missing{current}, True{}, saved), posts(tail, saved)) == _ : Posts}
      %retries(tail, sender, nonce, hash, raw) : {emit(R.decide(R.Missing{current}, True{}, saved), posts(tail, saved)) == emit(R.decide(R.Missing{current}, True{}, saved), _) : Posts}
      {==}
    case Con{Command{True{}, R.Known{_}}, tail}:
      retries(tail, sender, nonce, hash, raw)
    case Con{Command{False{}, R.Known{_}}, tail}:
      retries(tail, sender, nonce, hash, raw)

law first_submit:
  for +sender: String
  for +nonce: String
  for +hash: String
  for +payload: I.Octets
  for +sig: I.Octets
  {A.authorize(sender, sender, payload, sig, W.signed_packet(payload, sig)) == True{} : Bool} &
  {R.decide(R.Missing{nonce}, True{}, R.Saved{sender, nonce, hash, "0x" ++ D.hex_encode(W.signed_packet(payload, sig))}) ==
    R.Post{R.Saved{sender, nonce, hash, "0x" ++ D.hex_encode(W.signed_packet(payload, sig))}} : R.Decision}

def first_submit(sender, nonce, hash, payload, sig):
  +saved : R.Saved = R.Saved{sender, nonce, hash, "0x" ++ D.hex_encode(W.signed_packet(payload, sig))}
  %Str.eq_refl_sym(nonce) : {A.authorize(sender, sender, payload, sig, W.signed_packet(payload, sig)) == True{} : Bool} & {Bool.pick(R.Decision, _, R.Post{saved}, R.Report{"nonce conflict"}) == R.Post{saved} : R.Decision}
  (Auth.accepts_approved(sender, payload, sig), {==})
