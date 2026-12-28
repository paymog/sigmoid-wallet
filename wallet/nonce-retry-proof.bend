import Base
import bend-kit-int@0.2.0.0/int.bend as Int
import ./sol-retry.bend as R
import ../decoding.bend as D

def expected(status: Maybe<&2, String>, submit: Bool, +fresh: Bool, +held: Bool, +same: Bool, +unchanged: Bool, authorized: Bool, final: Bool, raw: D.Octets) -> R.Action:
  match status:
    case Some{+s}:
      consumed = fresh && (Bool.not(held) || (same && Bool.not(unchanged)))
      Bool.pick(R.Action, final || consumed, R.Stop{s}, R.Keep{s})
    case None{}:
      live = ((held && same) && unchanged) && authorized
      open = held && Bool.not(same && Bool.not(unchanged))
      attempt = Bool.pick(R.Action, live, Bool.pick(R.Action,submit,R.Send{raw},R.Keep{"missing"}), R.Keep{"nonce-blocked"})
      Bool.pick(R.Action, fresh, Bool.pick(R.Action,open,attempt,R.Stop{"nonce-unavailable"}),R.Keep{"nonce-stale"})

def exact(+fresh: Bool, +held: Bool, +same: Bool, +unchanged: Bool, +authorized: Bool, +status: Maybe<&2, String>, +final: Bool, +submit: Bool, +raw: D.Octets) ->
    {R.step(R.access(fresh,held,same,unchanged,authorized), status, final, submit, raw) == expected(status, submit, fresh, held, same, unchanged, authorized, final, raw) : R.Action}:
  match fresh held same unchanged authorized status final submit:
    case False{} _ _ _ _ None{} _ _: {==}
    case False{} _ _ _ _ Some{_} True{} _: {==}
    case False{} _ _ _ _ Some{_} False{} _: {==}
    case True{} False{} _ _ _ None{} _ _: {==}
    case True{} False{} _ _ _ Some{_} False{} _: {==}
    case True{} False{} _ _ _ Some{_} True{} _: {==}
    case True{} True{} False{} _ _ None{} _ _: {==}
    case True{} True{} False{} _ _ Some{_} False{} _: {==}
    case True{} True{} False{} _ _ Some{_} True{} _: {==}
    case True{} True{} True{} False{} _ None{} _ _: {==}
    case True{} True{} True{} False{} _ Some{_} False{} _: {==}
    case True{} True{} True{} False{} _ Some{_} True{} _: {==}
    case True{} True{} True{} True{} False{} None{} _ _: {==}
    case True{} True{} True{} True{} False{} Some{_} False{} _: {==}
    case True{} True{} True{} True{} False{} Some{_} True{} _: {==}
    case True{} True{} True{} True{} True{} None{} _ False{}: {==}
    case True{} True{} True{} True{} True{} None{} _ True{}: {==}
    case True{} True{} True{} True{} True{} Some{_} False{} _: {==}
    case True{} True{} True{} True{} True{} Some{_} True{} _: {==}

# A lagging node can return the previous value from before the pinned nonce existed. It cannot prove consumption.
law release:
  for +account: String
  for +payer: String
  for +value: String
  for +observed: String
  for +authority: String
  for +nonce: String
  for +saved: Int.U64
  for +slot: Int.U64
  for +held: Bool
  for +submit: Bool
  for +status: Maybe<&2, String>
  for +final: Bool
  for +raw: D.Octets
  {R.durable(account, payer, value, observed, authority, nonce, saved, slot, held, submit, status, final, raw) ==
    expected(status, submit, Int.U64.is_le(saved,slot), held, String.eq(account, observed), String.eq(value, nonce), String.eq(payer, authority), final, raw) : R.Action}

def release(account, payer, value, observed, authority, nonce, saved, slot, held, submit, status, final, raw):
  exact(Int.U64.is_le(saved,slot),held,String.eq(account,observed),String.eq(value,nonce),String.eq(payer,authority),status,final,submit,raw)
