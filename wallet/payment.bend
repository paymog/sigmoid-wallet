import Base
import ./account.bend as Account
import ./fee.bend as Fee
import ../amount.bend as Amount
import ../btc/intent.bend as Intent
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

type Payment is Data:
  Payment{outputs: List<&2, Tx.TxOut>, total: Int.U64, rate: Nat, cap: Int.U64}

def bounded(+s: String, n: Maybe<&2, Int.U64>) -> Maybe<&2, Int.U64>:
  match n:
    case None{}:
      None{}
    case Some{+value}:
      ok = String.eq(Int.U64.show(value), s) && Int.U64.is_le(value, Intent.max.money())
      Bool.pick(Maybe<&2, Int.U64>, ok, Some{value}, None{})

def sats(+text: String) -> Maybe<&2, Int.U64>:
  bounded(text, Int.U64.read(text))

def decimal(+whole: String, +tail: String) -> Maybe<&2, Int.U64>:
  +value = whole ++ String.take(tail ++ "00000000", 8n)
  ok = Nat.is_lt(0n, String.length(whole)) && Nat.is_le(String.length(whole), 8n) && Nat.is_le(String.length(tail), 8n) && Nat.is_lt(0n, String.length(tail))
  Bool.pick(Maybe<&2, Int.U64>, ok, bounded(Amount.trim(value), Int.U64.read(value)), None{})

def btc(parts: List<&2, String>) -> Maybe<&2, Int.U64>:
  match parts:
    case [whole]:
      decimal(whole, "0")
    case [whole, fraction]:
      decimal(whole, fraction)
    case _:
      None{}

def halves(+n: Int.U64) -> Tx.Sats:
  Tx.Sats{U32.to_nat(Int.U64.to_u32(Int.U64.shr(n, 32n))), U32.to_nat(Int.U64.to_u32(n))}

def dust(tap: Bool) -> Int.U64:
  Int.U64.from_u32(Bool.pick(U32, tap, 330, 294))

def output(account: Maybe<&2, Account.Account>, amount: Maybe<&2, Int.U64>) -> Maybe<&2, Tx.TxOut>:
  match account amount:
    case Some{Account.Account{_, _, _, kind, script}} Some{+n}:
      Bool.pick(Maybe<&2, Tx.TxOut>, Int.U64.is_le(dust(String.eq(kind, "P2TR")), n), Some{Tx.TxOut{halves(n), script}}, None{})
    case _ _:
      None{}

def cons(first: Maybe<&2, Tx.TxOut>, rest: Maybe<&2, List<&2, Tx.TxOut>>) -> Maybe<&2, List<&2, Tx.TxOut>>:
  match first rest:
    case Some{head} Some{tail}:
      Some{head <> tail}
    case _ _:
      None{}

def recipients(args: List<String>, +network: String, fuel: Nat) -> Maybe<&2, List<&2, Tx.TxOut>>:
  match args fuel:
    case Nil{} _:
      Some{[]}
    case Con{address, Con{value, rest}} 1n+k:
      cons(output(Account.inspect("btc", network, address), btc(String.split(value, '.'))), recipients(rest, network, k))
    case _ _:
      None{}

def output_size(xs: List<&2, Tx.TxOut>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Tx.TxOut{_, +script}, tail}:
      size = Nat.add(Tx.len(Tx.varint(Tx.len(script))), Tx.len(script))
      Nat.add(Nat.add(8n, size), output_size(tail))

def compact(n: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(n, 253n), 1n, 3n)

# A compressed P2WPKH witness uses at most 109 bytes, a key-path P2TR witness 67.
def weight(+wpkh: Nat, +tap: Nat, +outputs: List<&2, Tx.TxOut>) -> Nat:
  base = Nat.add(8n, Nat.add(compact(Nat.add(wpkh, tap)), compact(List.length(&2, Tx.TxOut, outputs))))
  stripped = Nat.mul(4n, Nat.add(base, output_size(outputs)))
  Nat.add(2n, Nat.add(stripped, Nat.add(Nat.mul(273n, wpkh), Nat.mul(231n, tap))))

def vbytes(units: Nat) -> Nat:
  Fee.round(units, 3n)

def cost(rate: Nat, units: Nat) -> Int.U64:
  Int.U64.mul(Int.U64.from_nat(rate), Int.U64.from_nat(vbytes(units)))

def within(+total: Int.U64, +cap: Int.U64, +rate: Nat, +units: Nat) -> Bool:
  +fee = cost(rate, units)
  Nat.is_lt(0n, rate) && Nat.is_le(rate, 4294967295n) && Nat.is_le(units, 400000n) && Int.U64.is_le(fee, cap) && Int.U64.is_le(fee, Int.U64.sub(Intent.max.money(), total))

def finish(total: Maybe<&2, Int.U64>, cap: Maybe<&2, Int.U64>, +rate: Nat, +outputs: List<&2, Tx.TxOut>, units: Nat) -> Maybe<&2, Payment>:
  match total cap:
    case Some{+sum} Some{+limit}:
      Bool.pick(Maybe<&2, Payment>, within(sum, limit, rate, units), Some{Payment{outputs, sum, rate, limit}}, None{})
    case _ _:
      None{}

def build(rows: Maybe<&2, List<&2, Tx.TxOut>>, rate: Maybe<&2, Nat>, limit: String, wpkh: Nat, tap: Nat) -> Maybe<&2, Payment>:
  match rows rate:
    case Some{Nil{}} _:
      None{}
    case Some{Con{+h, +t}} Some{n}:
      +outputs : List<&2, Tx.TxOut> = h <> t
      finish(Intent.total(outputs), sats(limit), n, outputs, weight(wpkh, tap, outputs))
    case _ _:
      None{}

def parse(args: List<String>, network: String, rate: String, cap: String, wpkh: Nat, tap: Nat) -> Maybe<&2, Payment>:
  build(recipients(args, network, 3225n), Nat.read(rate), cap, wpkh, tap)
