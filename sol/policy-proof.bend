import Base
import ./policy.bend as P
import ./message.bend as M
import ./build.bend as B
import ./request-spec.bend as S
import ./request-proof.bend as Request
import ./token.bend as T
import ./instruction-proof.bend as I
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ../amount-word.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int

def widen(amount: Int.U64) -> Word(256n):
  Int.U64{word} = amount
  Amount.join(64n, 192n, word, Word.zero(192n))

def expected(key: B.Bytes, units: B.Bytes) -> F.Payment:
  F.Payment{M.address(key), widen(M.amount.word(units))}

def covers(rows: List<&2, M.Transfer>, -xs: List<&2, F.Payment>) -> Type:
  match rows:
    case Nil{}:
      {xs == [] : List<&2, F.Payment>}
    case M.Transfer{key, units} <> rest:
      &tail: List<&2, F.Payment> -> {xs == expected(key, units) <> tail : List<&2, F.Payment>} & covers(rest, tail)

def all_rows(+rows: List<&2, M.Transfer>) -> covers(rows, P.payments(rows)):
  match rows:
    case Nil{}:
      {==}
    case M.Transfer{_, _} <> +rest:
      (P.payments(rest), ({==}, all_rows(rest)))

law native_instructions:
  for +msg: B.Bytes
  for +payer: B.Bytes
  for +network: String
  for +rows: List<&2, M.Transfer>
  for parsed: {M.parse(msg, payer) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  S.message(msg, payer, rows) &
  (&xs: List<&2, F.Payment> ->
    {P.native(network, M.address(payer), rows) == F.Facts{network, M.address(payer), R.Transfer{}, network ++ ":native", xs, Int.Int.bits(256n, 5000n)} : F.Facts} & covers(rows, xs))

def native_instructions(msg, payer, network, rows, parsed):
  (%parsed : S.holds(rs => S.message(msg, payer, rs), _)
   Request.parse.exact(msg, payer), (P.payments(rows), ({==}, all_rows(rows))))

law checked_instruction:
  for +msg: B.Bytes
  for +network: String
  for +payer: B.Bytes
  for +source: B.Bytes
  for +destination: B.Bytes
  for +mint: B.Bytes
  for +owner: B.Bytes
  for +block: B.Bytes
  for +units: B.Bytes
  for +decimals: Nat
  for valid: {T.valid(msg, T.Checked{payer, source, destination, mint, owner, block, units, decimals}) == True{} : Bool}
  {msg == T.message(T.Checked{payer, source, destination, mint, owner, block, units, decimals}) : B.Bytes} &
  {P.spl(network, M.address(payer), T.Checked{payer, source, destination, mint, owner, block, units, decimals}) ==
    F.Facts{network, M.address(payer), R.Transfer{}, network ++ (":spl:" ++ M.address(mint)), [expected(owner, units)], Int.Int.bits(256n, 5000n)} : F.Facts}

def checked_instruction(msg, network, payer, source, destination, mint, owner, block, units, decimals, valid):
  (I.lists.equal(msg, T.message(T.Checked{payer, source, destination, mint, owner, block, units, decimals}), valid), {==})
