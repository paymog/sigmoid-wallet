import Base
import ./coins.bend as Coins
import ./control.bend as Control
import ./public.bend as Public
import ./psbt.bend as B
import ./payment.bend as Payment
import ./select.bend as S
import ../bitcoin/address.bend as Addr
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as Intent
import ../input.bend as Input
import ../decoding.bend as Decode
import ./store.bend as Store
import ./reserve.bend as Reserve
import ./cursor.bend as Cursor

def network(s: String) -> IO(Addr.Network):
  match s:
    case "mainnet":
      IO.pure(Addr.Network, Addr.Main{})
    case "signet":
      IO.pure(Addr.Network, Addr.Signet{})
    case "regtest":
      IO.pure(Addr.Network, Addr.Regtest{})
    case _:
      IO.die(Addr.Network, 1, "Invalid Bitcoin network")

def origin(net: Addr.Network, parts: List<&2, String>) -> IO(B.Key):
  match parts:
    case [fp, account, xpub, branch, index]:
      do IO<B.Key>:
        side : Nat <- Input.require(Nat, Nat.read(branch), "Invalid branch")
        n : Nat <- Input.require(Nat, Nat.read(index), "Invalid index")
        Public.derive(net, fp, account, xpub, side, n)
    case _:
      IO.die(B.Key, 1, "Expected fingerprint:path:xpub:branch:index")

def outputs(tx: Tx.Tx) -> List<&2, Tx.TxOut>:
  Tx.Tx{_, _, outs, _} = tx
  outs

def output_script(out: Tx.TxOut) -> B.Octets:
  Tx.TxOut{_, script} = out
  script

def funding(net: Addr.Network, parts: List<&2, String>) -> IO(B.Funding):
  match parts:
    case id <> position <> raw <> fields:
      do IO<B.Funding>:
        txid : B.Octets <- Input.require(B.Octets, Decode.hex(id), "Invalid txid")
        +vout : Nat <- Input.require(Nat, Nat.read(position), "Invalid vout")
        bytes : B.Octets <- Input.require(B.Octets, Decode.hex(raw), "Expected full previous transaction")
        +parent : Tx.Tx <- Input.require(Tx.Tx, Tx.parse(bytes), "Invalid funding transaction")
        +hash : B.Octets <- Public.txid(parent)
        Input.check(Addr.same(hash, List.reverse(&2, Nat, txid)), "Funding transaction ID mismatch")
        +out : Tx.TxOut <- Input.require(Tx.TxOut, P.nth(Tx.TxOut, outputs(parent), vout), "No such funding output")
        +key : B.Key <- origin(net, fields)
        Input.check(Addr.same(output_script(out), B.script(key)), "Funding script mismatch")
        return B.Funding{Tx.OutPoint{hash, vout}, parent, out, key}
    case _:
      IO.die(B.Funding, 1, "Invalid funding record")

def read(xs: List<String>, +net: Addr.Network) -> IO(List<&2, B.Funding>):
  match xs:
    case Nil{}:
      IO.pure(List<&2, B.Funding>, [])
    case Con{head, tail}:
      do IO<List<&2, B.Funding>>:
        coin : B.Funding <- funding(net, String.split(head, ':'))
        rest : List<&2, B.Funding> <- read(tail, net)
        return coin <> rest

def available(rows: List<&2, B.Funding>) -> S.Inputs:
  match rows:
    case Nil{}:
      []
    case Con{B.Funding{Tx.OutPoint{id, vout}, _, Tx.TxOut{amount, _}, B.OriginKey{tap, _, _, _}}, rest}:
      S.Input{Decode.hex_encode(id) ++ ":" ++ Nat.show(vout), Intent.amount(amount), tap, True{}} <> available(rest)

def change(amount: Tx.Sats, key: B.Key) -> B.Change:
  match amount:
    case Tx.Sats{0n, 0n}:
      B.Exact{}
    case Tx.Sats{hi, lo}:
      B.Reserved{Tx.Sats{hi, lo}, key}

def txouts(payment: Payment.Payment) -> List<&2, Tx.TxOut>:
  Payment.Payment{outs, _, _, _} = payment
  outs

def encode(rules: Control.Rules, plan: S.Plan, +funds: List<&2, B.Funding>, payment: Payment.Payment, key: B.Key) -> IO(String):
  S.Plan{selected, _, amount} = plan
  +outs = txouts(payment)
  +extra = change(amount, key)
  chosen = List.take(&2, B.Funding, funds, List.length(&2, S.Input, selected))
  +encoded = P.serialize.base64(B.build(List.reverse(&2, B.Funding, chosen), outs, extra))
  do IO<String>:
    decoded : P.Psbt <- Input.require(P.Psbt, P.parse.base64(encoded), "Invalid constructed PSBT")
    +tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(decoded), "Missing unsigned transaction")
    Input.check(Control.valid(Tx.inputs(tx), rules), "Frozen or unselected input")
    Input.check(Addr.same(Tx.outs(outputs(tx)), Tx.outs(B.append_change(extra, outs))), "Payment output mismatch")
    return encoded

def tap(key: B.Key) -> Bool:
  B.OriginKey{kind, _, _, _} = key
  kind

def reserved(net: Addr.Network, desc: String, fields: List<&2, String>, index: Nat) -> IO(B.Key):
  match fields:
    case [origin_text, suffix]:
      +source = String.drop(origin_text, Bool.pick(Nat, String.starts_with(desc, "tr(["), 4n, 6n))
      Public.derive(net, String.take(source, 8n), "m" ++ String.drop(source, 8n), String.take(suffix, 111n), 1n, index)
    case _:
      IO.die(B.Key, 1, "Invalid stored change origin")

def need_change(plan: S.Plan) -> Bool:
  match plan:
    case S.Plan{_, _, Tx.Sats{0n, 0n}}:
      False{}
    case _:
      True{}

def construct(rules: Control.Rules, +db: U32, +desc: String, net: Addr.Network, +funds: List<&2, B.Funding>, +payment: Payment.Payment) -> IO(String):
  do IO<String>:
    +xpub : String <- Reserve.identity(String.split(desc, ']'))
    +state : Cursor.Cursors <- Reserve.ready(db, xpub)
    +key : B.Key <- reserved(net, desc, String.split(desc, ']'), Cursor.get(True{}, state))
    +plan : S.Plan <- Input.require(S.Plan, S.select(available(funds), payment, tap(key)), "Cannot fund payment")
    encoded : String <- encode(rules, plan, funds, payment, key)
    next : Cursor.Cursors = Bool.pick(Cursor.Cursors, need_change(plan), Cursor.advance(True{}, state), state)
    Store.execute(db, "UPDATE cursors SET internal=? WHERE xpub=?", [Nat.show(Cursor.get(True{}, next)), xpub])
    return encoded

def pay(args: List<String>, +net: String, rate: String, cap: String, file: String, +name: String, recipients: List<String>) -> IO(Unit):
  do IO<Unit>:
    +network_id : Addr.Network <- network(net)
    payment : Payment.Payment <- Input.require(Payment.Payment, Payment.parse(recipients, net, rate, cap, 0n, 1n), "Invalid payment")
    funds : List<&2, B.Funding> <- read(args, network_id)
    +db : U32 <- Store.open(file)
    desc : String <- Store.scalar(db, "SELECT change FROM descriptors JOIN profiles USING(name) WHERE name=? AND network=?", [name, net])
    rules : Control.Rules <- Coins.rules(db, name, None{})
    encoded : String <- construct(rules, db, desc, network_id, funds, payment)
    Store.finish(db)
    IO.print(encoded)

def split(xs: List<String>, net: String, rate: String, cap: String, file: String, name: String, acc: List<String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.die(Unit, 2, "Expected --inputs and funding records")
    case Con{"--inputs", rest}:
      pay(rest, net, rate, cap, file, name, List.reverse(&1, String, acc))
    case Con{head, tail}:
      split(tail, net, rate, cap, file, name, head <> acc)

def run(args: List<String>) -> IO(Unit):
  match args:
    case file <> name <> net <> rate <> cap <> rest:
      split(rest, net, rate, cap, file, name, [])
    case _:
      IO.die(Unit, 2, "Expected DB NAME NETWORK RATE CAP ADDRESS BTC ... --inputs RECORD ...")
