import Base
import ./sol-retry.bend as R
import ../sol/returned.bend as Packet
import ../sol/returned-proof.bend as Auth
import ../sol/instruction-proof.bend as I
import ../decoding.bend as D
import bend-kit-int@0.2.0.0/int.bend as Int

type Observation is Data:
  Observation{missing: Bool, submit: Bool, height: Int.U64, valid: Bool, status: String}

def Posts() -> Data:
  List<&2, D.Octets>

def send(decision: R.Decision, valid: Bool, raw: D.Octets) -> Maybe<&2, D.Octets>:
  match decision:
    case R.Report{_}:
      None{}
    case R.CheckHash{}:
      R.release(valid, raw)

def emit(m: Maybe<&2, D.Octets>, rest: Posts) -> Posts:
  match m:
    case Some{packet}:
      packet <> rest
    case None{}:
      rest

def posts(xs: List<&2, Observation>, +expiry: Int.U64, +raw: D.Octets) -> Posts:
  match xs:
    case Nil{}:
      []
    case Con{Observation{missing, submit, height, valid, status}, rest}:
      emit(send(R.decide(missing, submit, R.current(height, expiry), status), valid, raw), posts(rest, expiry, raw))

def expected(xs: List<&2, Observation>, +expiry: Int.U64, +packet: D.Octets) -> Posts:
  match xs:
    case Nil{}:
      []
    case Con{Observation{missing, submit, height, valid, _}, rest}:
      +tail = expected(rest, expiry, packet)
      Bool.pick(Posts, missing && (submit && (Int.U64.is_le(height, expiry) && valid)), packet <> tail, tail)

def action(+missing: Bool, +submit: Bool, +live: Bool, +valid: Bool, status: String, +raw: D.Octets, +tail: Posts) ->
  {emit(send(R.decide(missing, submit, live, status), valid, raw), tail) == Bool.pick(Posts, missing && (submit && (live && valid)), raw <> tail, tail) : Posts}:
  match missing submit live valid:
    case False{} _ _ _:
      {==}
    case True{} False{} False{} _:
      {==}
    case True{} False{} True{} _:
      {==}
    case True{} True{} False{} _:
      {==}
    case True{} True{} True{} False{}:
      {==}
    case True{} True{} True{} True{}:
      {==}

def trace(+xs: List<&2, Observation>, +expiry: Int.U64, +raw: D.Octets) -> {posts(xs, expiry, raw) == expected(xs, expiry, raw) : Posts}:
  match xs:
    case Nil{}:
      {==}
    case Con{Observation{+missing, +submit, +height, +valid, +status}, +rest}:
      +live = Int.U64.is_le(height, expiry)
      +next = send(R.decide(missing, submit, live, status), valid, raw)
      %action(missing, submit, live, valid, status, raw, expected(rest, expiry, raw)) : {emit(next, posts(rest, expiry, raw)) == _ : Posts}
      %trace(rest, expiry, raw) : {emit(next, posts(rest, expiry, raw)) == emit(next, _) : Posts}
      {==}

law authorized_retries:
  for +xs: List<&2, Observation>
  for +expiry: Int.U64
  for +saved: D.Octets
  for +signature: D.Octets
  for +raw: D.Octets
  for ok: {Packet.matches(saved, signature, raw) == True{} : Bool}
  {posts(xs, expiry, raw) == expected(xs, expiry, 1n <> List.append(&2, Nat, signature, saved)) : Posts}

def authorized_retries(xs, expiry, saved, signature, raw, ok):
  +packet : D.Octets = 1n <> List.append(&2, Nat, signature, saved)
  %I.lists.equal(packet, raw, ok) : {posts(xs, expiry, _) == expected(xs, expiry, packet) : Posts}
  trace(xs, expiry, packet)

law live_submit:
  for +saved: D.Octets
  for +signature: D.Octets
  for +height: Int.U64
  for +expiry: Int.U64
  for live: {Int.U64.is_le(height, expiry) == True{} : Bool}
  {Packet.matches(saved, signature, 1n <> List.append(&2, Nat, signature, saved)) == True{} : Bool} &
  {send(R.decide(True{}, True{}, R.current(height, expiry), "missing"), True{}, 1n <> List.append(&2, Nat, signature, saved)) == Some{1n <> List.append(&2, Nat, signature, saved)} : Maybe<&2, D.Octets>}

def live_submit(saved, signature, height, expiry, live):
  +packet : D.Octets = 1n <> List.append(&2, Nat, signature, saved)
  %Equal.sym(Bool, Int.U64.is_le(height, expiry), True{}, live) : {Packet.matches(saved, signature, packet) == True{} : Bool} & {send(R.decide(True{}, True{}, _, "missing"), True{}, packet) == Some{packet} : Maybe<&2, D.Octets>}
  (Auth.accepts_return(saved, signature), {==})
