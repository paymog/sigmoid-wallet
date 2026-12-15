import Base
import ./ledger.bend as L
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-mathlib@0.8.0.0/string.bend as S

law duplicate:
  for +rows: L.Ledger
  for +coin: L.Coin
  {L.observe(L.observe(rows, coin), coin) == L.observe(rows, coin) : L.Ledger}

def replace(+coin: L.Coin, +rest: L.Ledger) -> {L.observe(coin <> rest, coin) == coin <> rest : L.Ledger}:
  %Equal.sym(Bool, String.eq(L.key(coin), L.key(coin)), True{}, S.eq_refl(L.key(coin))) :
    {L.put(_, coin, coin, rest, u => L.observe(rest, coin)) == coin <> rest : L.Ledger}
  {==}

def duplicate_step(+same: Bool, +head: L.Coin, +rest: L.Ledger, +coin: L.Coin,
  e: {String.eq(L.key(coin), L.key(head)) == same : Bool},
  ih: {L.observe(L.observe(rest, coin), coin) == L.observe(rest, coin) : L.Ledger}) ->
  {L.observe(L.put(same, coin, head, rest, u => L.observe(rest, coin)), coin) == L.put(same, coin, head, rest, u => L.observe(rest, coin)) : L.Ledger}:
  match same:
    case True{}:
      replace(coin, rest)
    case False{}:
      %Equal.sym(Bool, String.eq(L.key(coin), L.key(head)), False{}, e) :
        {L.put(_, coin, head, L.observe(rest, coin), u => L.observe(L.observe(rest, coin), coin)) == head <> L.observe(rest, coin) : L.Ledger}
      Equal.cong(L.Ledger, L.Ledger, xs => head <> xs, L.observe(L.observe(rest, coin), coin), L.observe(rest, coin), ih)

def duplicate(rows, coin):
  match rows:
    case Nil{}:
      replace(coin, [])
    case Con{+head, +rest}:
      duplicate_step(String.eq(L.key(coin), L.key(head)), head, rest, coin, {==}, duplicate(rest, coin))

def credits(rows: L.Ledger) -> List<&2, Int.U64>:
  match rows:
    case Nil{}:
      []
    case Con{L.Coin{_, value, L.Confirmed{}}, rest}:
      value <> credits(rest)
    case Con{_, rest}:
      credits(rest)

def sum(xs: List<&2, Int.U64>, total: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  match xs total:
    case Nil{} _:
      total
    case Con{_, _} None{}:
      None{}
    case Con{+amount, rest} Some{+n}:
      sum(rest, Intent.total.next(Int.U64.is_le(amount, Int.U64.sub(Intent.max.money(), n)), Int.U64.add(n, amount)))

law accounting:
  for +rows: L.Ledger
  {L.spendable(rows) == sum(credits(rows), Some{Int.U64.from_u32(0)}) : Maybe<&2, Int.U64>}

def failed(xs: List<&2, Int.U64>) -> {None{} == sum(xs, None{}) : Maybe<&2, Int.U64>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def exact(+rows: L.Ledger, +total: Maybe<&2, Int.U64>) ->
  {L.balance(rows, total) == sum(credits(rows), total) : Maybe<&2, Int.U64>}:
  match rows total:
    case Nil{} _:
      {==}
    case Con{+head, +rest} None{}:
      failed(credits(head <> rest))
    case Con{L.Coin{_, amount, L.Confirmed{}}, rest} Some{n}:
      exact(rest, L.add(n, amount))
    case Con{L.Coin{_, _, L.Reserved{}}, rest} Some{n}:
      exact(rest, Some{n})
    case Con{L.Coin{_, _, L.Pending{}}, rest} Some{n}:
      exact(rest, Some{n})
    case Con{L.Coin{_, _, L.Immature{}}, rest} Some{n}:
      exact(rest, Some{n})
    case Con{L.Coin{_, _, L.Spent{_}}, rest} Some{n}:
      exact(rest, Some{n})

def accounting(rows):
  exact(rows, Some{Int.U64.from_u32(0)})
