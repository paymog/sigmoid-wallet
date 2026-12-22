import Base
import ../bitcoin/address.bend as Addr
import ./package.bend as Package
import ./funding.bend as F
import ./build.bend as Build
import ./bump.bend as Bump
import ./sigcheck.bend as Sigcheck
import ./prepare.bend as Prepare
import ./payment.bend as Payment
import ./psbt.bend as B
import ./profile.bend as Profile
import ./reserve.bend as Reserve
import ./cursor.bend as C
import ./store.bend as Store
import ./core.bend as Core
import ./watch.bend as W
import ./coins.bend as Coins
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as I
import ../input.bend as Input
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-json@0.7.3.3/json.bend as Json

def parent_fee(saved: P.Psbt) -> IO(Tx.Sats):
  P.Psbt{global, +maps, metadata} = saved
  do IO<Tx.Sats>:
    tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(P.Psbt{global, maps, metadata}), "Missing parent transaction")
    prev : List<&2, Tx.TxOut> <- Sigcheck.prevouts(maps)
    sum : Int.U64 <- Input.require(Int.U64, I.total(prev), "Invalid parent inputs")
    Bump.fee(Payment.halves(sum), Build.outputs(tx))

def render(value: Tx.Sats) -> String:
  Int.U64.show(I.amount(value))

def make(+fund: B.Funding, recipients: String, +key: B.Key, +parent: Tx.Sats, +fee: Tx.Sats, cap: Tx.Sats) -> IO(String):
  B.Funding{_, _, Tx.TxOut{+value, _}, _} = fund
  do IO<String>:
    Input.check(Bool.not(Int.U64.is_zero(I.amount(fee))), "Zero child fee")
    +out : Int.U64 <- Input.require(Int.U64, I.fee(I.amount(value), I.amount(fee)), "Child fee exceeds wallet output")
    Input.check(Int.U64.is_le(Payment.dust(Nat.is_eq(Tx.len(B.script(key)), 34n)), out), "Dust child output")
    +amount : Tx.Sats = Payment.halves(out)
    total : Int.U64 <- Input.require(Int.U64, Package.child(fund, recipients, parent, amount, cap), "Not parent change or package fee exceeds cap")
    child : P.Psbt <- Input.require(P.Psbt, F.export([fund], [], B.Reserved{amount, key}, fee, I.amount(fee)), "Unbalanced child")
    IO.print_err("Parent: " ++ render(parent) ++ " sat  Child: " ++ render(fee) ++ " sat  Package: " ++ Int.U64.show(total) ++ " sat")
    return P.serialize.base64(child)

def run(args: List<String>, file: String, +parent: String, +network: String, port: String, cookie: String) -> IO(Unit):
  match args:
    case [+id, +vout, +cost, limit]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid child ID")
        fee : Tx.Sats <- Bump.amount(cost)
        cap : Tx.Sats <- Bump.amount(limit)
        +node : Core.Node <- Core.connect(network, port, cookie)
        +db : U32 <- Store.plan(file, parent, "plans")
        Coins.schema(db)
        +name : String <- Store.scalar(db, "SELECT name FROM plans WHERE id=? AND network=? AND state='submitted' AND recipients<>''", [parent, network])
        +txid : String <- Store.scalar(db, "SELECT txid FROM submissions WHERE plan=?", [parent])
        _ : Json.Val <- W.get(node, "getmempoolentry", [W.string(txid)])
        +tip : String <- Store.scalar(db, "SELECT tip FROM checkpoints WHERE name=?", [name])
        +desc : String <- Store.scalar(db, "SELECT change FROM descriptors WHERE name=?", [name])
        origin : String <- Store.scalar(db, "SELECT substr(a.desc,instr(a.desc,'[')+1,8)||':'||substr(p.path,1,length(p.path)-4)||':'||substr(a.desc,instr(a.desc,']')+1,111)||':1:'||a.idx FROM ledger l JOIN profiles p USING(name) JOIN activity a ON a.address=l.address WHERE l.name=? AND l.txid=? AND CAST(l.vout AS TEXT)=? AND a.desc=? AND l.status='pending' AND NOT EXISTS(SELECT 1 FROM frozen f WHERE f.name=l.name AND f.point=l.txid||':'||l.vout)", [name, txid, vout, desc])
        raw : String <- Store.scalar(db, "SELECT raw FROM checked WHERE plan=?", [parent])
        +net : Addr.Network <- Build.network(network)
        +keys : Build.Source <- Build.source(desc, net)
        +fund : B.Funding <- Build.funding(net, txid <> vout <> raw <> String.split(origin, ':'), keys)
        Prepare.reserve(B.inputs([fund]), db, node, tip, network, id)
        text : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=?", [parent])
        saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(text), "Invalid parent PSBT")
        paid : Tx.Sats <- parent_fee(saved)
        +xpub : String <- Reserve.identity(db, desc)
        +state : C.Cursors <- Reserve.ready(db, xpub)
        key : B.Key <- Build.change_key(keys, net, desc, C.get(True{}, state))
        recipients : String <- Store.scalar(db, "SELECT recipients FROM plans WHERE id=?", [parent])
        +encoded : String <- make(fund, recipients, key, paid, fee, cap)
        Store.execute(db, "UPDATE cursors SET internal=? WHERE xpub=?", [Nat.show(C.get(True{}, C.advance(True{}, state))), xpub])
        Store.execute(db, "INSERT INTO plans(id,name,network,tip,recipients,rate,cap,psbt) VALUES(?,?,?,?,'','0',?,?)", [id, name, network, tip, cost, encoded])
        Store.finish(db)
        IO.print(encoded)
    case _:
      IO.die(Unit, 2, "Expected CHILD VOUT CHILD_FEE_SAT PACKAGE_CAP_SAT")
