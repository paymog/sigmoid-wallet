import Base
import ./coins.bend as Coins
import ./control.bend as Control
import ./public.bend as Public
import ./psbt.bend as B
import ./payment.bend as Payment
import ./select.bend as S
import ./funding.bend as F
import ../bitcoin/address.bend as Addr
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../input.bend as Input
import ../decoding.bend as Decode
import ./store.bend as Store
import ./reserve.bend as Reserve
import ./cursor.bend as Cursor
import ./multi.bend as M
import ./multifund.bend as MF
import ./multikeys.bend as MK

def network.of(s: String) -> Maybe<&2, Addr.Network>:
  match s:
    case "mainnet": Some{Addr.Main{}}
    case "signet": Some{Addr.Signet{}}
    case "regtest": Some{Addr.Regtest{}}
    case _: None{}

def network(s: String) -> IO(Addr.Network):
  Input.require(Addr.Network, network.of(s), "Invalid Bitcoin network")

def origin(net: Addr.Network, parts: List<&2, String>) -> IO(B.Key):
  match parts:
    case [fp, account, xpub, branch, index]:
      do IO<B.Key>:
        side : Nat <- Input.require(Nat, Nat.read(branch), "Invalid branch")
        n : Nat <- Input.require(Nat, Nat.read(index), "Invalid index")
        Public.derive(net, fp, account, xpub, side, n)
    case _:
      IO.die(B.Key, 1, "Expected fingerprint:path:xpub:branch:index")

# Where the keys of a profile come from: one account key, or the cosigners of a sorted multisig.
type Source is Data:
  Single{}
  Multi{threshold: Nat, accounts: List<&2, MK.Account>}

def source.of(parsed: Maybe<&2, M.Parsed>, net: Addr.Network) -> IO(Source):
  match parsed:
    case None{}:
      IO.die(Source, 1, "Invalid stored multisig descriptor")
    case Some{M.Parsed{k, cs}}:
      do IO<Source>:
        accounts : List<&2, MK.Account> <- MK.accounts(cs, net)
        return Multi{k, accounts}

def source.kind(multi: Bool, desc: String, net: Addr.Network) -> IO(Source):
  match multi:
    case True{}:
      source.of(M.parse(desc), net)
    case False{}:
      IO.pure(Source, Single{})

def source(+desc: String, net: Addr.Network) -> IO(Source):
  source.kind(String.starts_with(desc, "wsh("), desc, net)

def cosigned(k: Nat, accounts: List<&2, MK.Account>, parts: List<&2, String>) -> IO(B.Key):
  match parts:
    case [_, _, _, branch, index]:
      do IO<B.Key>:
        side : Nat <- Input.require(Nat, Nat.read(branch), "Invalid branch")
        n : Nat <- Input.require(Nat, Nat.read(index), "Invalid index")
        MK.key(k, accounts, side, n)
    case _:
      IO.die(B.Key, 1, "Expected fingerprint:path:xpub:branch:index")

def keyed(source: Source, net: Addr.Network, parts: List<&2, String>) -> IO(B.Key):
  match source:
    case Single{}:
      origin(net, parts)
    case Multi{k, accounts}:
      cosigned(k, accounts, parts)

def outputs(tx: Tx.Tx) -> List<&2, Tx.TxOut>:
  Tx.Tx{_, _, outs, _} = tx
  outs

def output_script(out: Tx.TxOut) -> B.Octets:
  Tx.TxOut{_, script} = out
  script

def funding(net: Addr.Network, parts: List<&2, String>, source: Source) -> IO(B.Funding):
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
        +key : B.Key <- keyed(source, net, fields)
        Input.check(Addr.same(output_script(out), B.script(key)), "Funding script mismatch")
        return B.Funding{Tx.OutPoint{hash, vout}, parent, out, key}
    case _:
      IO.die(B.Funding, 1, "Invalid funding record")

def read(xs: List<String>, +net: Addr.Network, +source: Source) -> IO(List<&2, B.Funding>):
  match xs:
    case Nil{}:
      IO.pure(List<&2, B.Funding>, [])
    case Con{head, tail}:
      do IO<List<&2, B.Funding>>:
        coin : B.Funding <- funding(net, String.split(head, ':'), source)
        rest : List<&2, B.Funding> <- read(tail, net, source)
        return coin <> rest

def txouts(payment: Payment.Payment) -> List<&2, Tx.TxOut>:
  Payment.Payment{outs, _, _, _} = payment
  outs

def encode(rules: Control.Rules, plan: S.Plan, +funds: List<&2, B.Funding>, payment: Payment.Payment, key: B.Key) -> IO(String):
  S.Plan{selected, fee, amount} = plan
  Payment.Payment{+outs, _, _, cap} = payment
  +extra = F.change(amount, key)
  chosen = List.take(&2, B.Funding, funds, List.length(&2, S.Input, selected))
  do IO<String>:
    file : P.Psbt <- Input.require(P.Psbt, F.export(List.reverse(&2, B.Funding, chosen), outs, extra, fee, cap), "Unbalanced payment")
    +encoded : String = P.serialize.base64(file)
    decoded : P.Psbt <- Input.require(P.Psbt, P.parse.base64(encoded), "Invalid constructed PSBT")
    +tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(decoded), "Missing unsigned transaction")
    Input.check(Control.valid(Tx.inputs(tx), rules), "Frozen or unselected input")
    Input.check(Addr.same(Tx.outs(outputs(tx)), Tx.outs(B.append_change(extra, outs))), "Payment output mismatch")
    return encoded

def tap(key: B.Key) -> Bool:
  B.OriginKey{kind, _, _, _, _, _} = key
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

def change_key(source: Source, net: Addr.Network, +desc: String, index: Nat) -> IO(B.Key):
  match source:
    case Single{}:
      reserved(net, desc, String.split(desc, ']'), index)
    case Multi{k, accounts}:
      MK.key(k, accounts, 1n, index)

def witness_size(key: B.Key) -> Nat:
  B.OriginKey{_, _, _, _, witness, _} = key
  Tx.len(witness)

def plan(source: Source, funds: List<&2, B.Funding>, payment: Payment.Payment, key: B.Key) -> IO(S.Plan):
  match source:
    case Single{}:
      Input.require(S.Plan, S.select(F.available(funds), payment, tap(key)), "Cannot fund payment")
    case Multi{+k, _}:
      +size = witness_size(key)
      do IO<S.Plan>:
        Input.check(MF.supported(k, size), "Unsupported multisig script")
        Input.require(S.Plan, MF.select(F.available(funds), payment, k, size), "Cannot fund payment")

def construct(+payment: Payment.Payment, rules: Control.Rules, +db: U32, +desc: String, net: Addr.Network, +funds: List<&2, B.Funding>, +source: Source) -> IO(String):
  do IO<String>:
    +xpub : String <- Reserve.identity(db, desc)
    +state : Cursor.Cursors <- Reserve.ready(db, xpub)
    +key : B.Key <- change_key(source, net, desc, Cursor.get(True{}, state))
    +plan : S.Plan <- plan(source, funds, payment, key)
    encoded : String <- encode(rules, plan, funds, payment, key)
    next : Cursor.Cursors = Bool.pick(Cursor.Cursors, need_change(plan), Cursor.advance(True{}, state), state)
    Store.execute(db, "UPDATE cursors SET internal=? WHERE xpub=?", [Nat.show(Cursor.get(True{}, next)), xpub])
    return encoded

def pay(args: List<String>, +net: String, rate: String, cap: String, file: String, +name: String, recipients: List<String>) -> IO(Unit):
  do IO<Unit>:
    +network_id : Addr.Network <- network(net)
    payment : Payment.Payment <- Input.require(Payment.Payment, Payment.parse(recipients, net, rate, cap, 0n, 1n), "Invalid payment")
    +db : U32 <- Store.open(file)
    +desc : String <- Store.scalar(db, "SELECT change FROM descriptors JOIN profiles USING(name) WHERE name=? AND network=?", [name, net])
    +keys : Source <- source(desc, network_id)
    funds : List<&2, B.Funding> <- read(args, network_id, keys)
    rules : Control.Rules <- Coins.rules(db, name, None{})
    encoded : String <- construct(payment, rules, db, desc, network_id, funds, keys)
    Store.finish(db)
    IO.print(encoded)

def split(xs: List<String>, inputs: Bool, net: String, rate: String, cap: String, file: String, name: String, acc: List<String>) -> IO(Unit):
  match xs inputs acc:
    case rest True{} Con{_, pairs}:
      pay(rest, net, rate, cap, file, name, List.reverse(&1, String, pairs))
    case Nil{} _ _:
      IO.die(Unit, 2, "Expected --inputs and funding records")
    case Con{+head, tail} _ pairs:
      split(tail, String.eq(head, "--inputs"), net, rate, cap, file, name, head <> pairs)

def run(args: List<String>) -> IO(Unit):
  match args:
    case file <> name <> net <> rate <> cap <> rest:
      split(rest, False{}, net, rate, cap, file, name, [])
    case _:
      IO.die(Unit, 2, "Expected DB NAME NETWORK RATE CAP ADDRESS BTC ... --inputs RECORD ...")
