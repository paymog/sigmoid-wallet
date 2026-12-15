import Base
import ../btc/intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int

type Status is Data:
  Pending{}
  Reserved{}
  Immature{}
  Confirmed{}
  Spent{by: String}

type Coin is Data:
  Coin{outpoint: String, value: Int.U64, status: Status}

def Ledger() -> Data:
  List<&2, Coin>

def key(coin: Coin) -> String:
  Coin{outpoint, _, _} = coin
  outpoint

def put(same: Bool, new: Coin, old: Coin, tail: Ledger, next: Unit -> Ledger) -> Ledger:
  match same:
    case True{}:
      new <> tail
    case False{}:
      old <> next(Unit{})

def observe(rows: Ledger, +coin: Coin) -> Ledger:
  match rows:
    case Nil{}:
      [coin]
    case Con{+head, +rest}:
      put(String.eq(key(coin), key(head)), coin, head, rest, u => observe(rest, coin))

def eligible(c: Coin) -> Bool:
  match c:
    case Coin{_, _, Confirmed{}}:
      True{}
    case _:
      False{}

def value(c: Coin) -> Int.U64:
  Coin{_, v, _} = c
  v

def add(+total: Int.U64, +amount: Int.U64) -> Maybe<&2, Int.U64>:
  Intent.total.next(Int.U64.is_le(amount, Int.U64.sub(Intent.max.money(), total)), Int.U64.add(total, amount))

def balance(rows: Ledger, sum: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  match rows sum:
    case Nil{} _:
      sum
    case Con{_, _} None{}:
      None{}
    case Con{+coin, rest} Some{+total}:
      balance(rest, Bool.pick(Maybe<&2, Int.U64>, eligible(coin), add(total, value(coin)), Some{total}))

def spendable(rows: Ledger) -> Maybe<&2, Int.U64>:
  balance(rows, Some{Int.U64.from_u32(0)})
