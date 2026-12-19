import Base
import ./rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as I

type Payment is Data:
  Payment{recipient: String, amount: Word(256n)}

type Facts is Data:
  Facts{network: String, signer: String, action: R.Action, asset: String, payments: List<&2, Payment>, fee: Word(256n)}

def add(w: Word(256n), rest: Maybe<&2, Word(256n)>) -> Maybe<&2, Word(256n)>:
  match rest:
    case None{}:
      None{}
    case Some{sum}:
      I.Int.checked(256n, I.Int.add_ov(256n, False{}, w, sum))

def total(payments: List<&2, Payment>) -> Maybe<&2, Word(256n)>:
  match payments:
    case Nil{}:
      Some{Word.zero(256n)}
    case Payment{_, w} <> rest:
      add(w, total(rest))

def decimal(w: Word(256n)) -> String:
  I.Int.show(256n, False{}, 10, w)

def payment_lines(xs: List<&2, Payment>) -> List<&2, String>:
  match xs:
    case Nil{}:
      [""]
    case Payment{id, w} <> rest:
      ("recipient " ++ id) <> ("amount " ++ decimal(w)) <> payment_lines(rest)

def lines(f: Facts) -> List<&2, String>:
  Facts{net, id, R.Transfer{}, asset, xs, fee} = f
  "facts 1" <> ("network " ++ net) <> ("signer " ++ id) <> "action transfer" <> ("asset " ++ asset) <> ("fee " ++ decimal(fee)) <> payment_lines(xs)

def show(f: Facts) -> String:
  String.join(lines(f), "\n")

def recipients(xs: List<&2, Payment>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Payment{id, _} <> rest:
      R.identity(id) && recipients(rest)

def valid(f: Facts) -> Bool:
  Facts{net, id, _, asset, xs, _} = f
  R.asset_id(String.split(asset, ':'), net) && R.identity(id) && recipients(xs)

def prepend(id: String, amount: Maybe<&2, Word(256n)>, xs: Maybe<&2, List<&2, Payment>>) -> Maybe<&2, List<&2, Payment>>:
  match amount xs:
    case Some{w} Some{rest}:
      Some{Payment{id, w} <> rest}
    case _ _:
      None{}

def decode_payments(xs: List<&2, String>) -> Maybe<&2, List<&2, Payment>>:
  match xs:
    case [_]:
      Some{[]}
    case id <> amount <> rest:
      prepend(R.drop(10n, id), R.limit(R.drop(7n, amount)), decode_payments(rest))
    case _:
      None{}

def assemble(net: String, id: String, asset: String, fee: Maybe<&2, Word(256n)>, xs: Maybe<&2, List<&2, Payment>>) -> Maybe<&2, Facts>:
  match fee xs:
    case Some{w} Some{payments}:
      Some{Facts{net, id, R.Transfer{}, asset, payments, w}}
    case _ _:
      None{}

# Only the exact rendering, including the action line, can pass verify.
def decode(xs: List<&2, String>) -> Maybe<&2, Facts>:
  match xs:
    case _ <> net <> id <> _ <> asset <> fee <> rest:
      assemble(R.drop(8n, net), R.drop(7n, id), R.drop(6n, asset), R.limit(R.drop(4n, fee)), decode_payments(rest))
    case _:
      None{}

def accept(ok: Bool, f: Facts) -> Maybe<&2, Facts>:
  match ok:
    case True{}:
      Some{f}
    case False{}:
      None{}

def verify(m: Maybe<&2, Facts>, text: String) -> Maybe<&2, Facts>:
  match m:
    case None{}:
      None{}
    case Some{+f}:
      accept(Bool.and(valid(f), String.eq(show(f), text)), f)

def parse(+text: String) -> Maybe<&2, Facts>:
  verify(decode(String.lines(text)), text)
