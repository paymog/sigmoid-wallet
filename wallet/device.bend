import Base
import ./evidence.bend as E
import ./public.bend as Public
import ./store.bend as Store
import ./tracking.bend as Tracking
import ./build.bend as Build
import ./bump.bend as Bump
import ./preflight.bend as Preflight
import ./payment.bend as Payment
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../btc/intent.bend as I
import ../input.bend as Input
import ../decoding.bend as Decode
import bend-kit-int@0.2.0.0/int.bend as Int

def ids(maps: List<&2, List<&2, P.Entry>>) -> IO(List<&2, E.Octets>):
  match maps:
    case Nil{}:
      IO.pure(List<&2, E.Octets>, [])
    case Con{m, rest}:
      do IO<List<&2, E.Octets>>:
        parent : Tx.Tx <- Input.require(Tx.Tx, P.in.non_witness_utxo(m), "Missing full previous transaction")
        id : E.Octets <- Public.txid(parent)
        tail : List<&2, E.Octets> <- ids(rest)
        return id <> tail

def numbers(steps: List<&2, Bip.Step>) -> List<&2, Nat>:
  match steps:
    case Nil{}:
      []
    case Con{Bip.Step{index, hard}, rest}:
      Bip.child.number(hard, index) <> numbers(rest)

def address(+net: Addr.Network, dst: Addr.Script) -> IO(String):
  match dst:
    case Addr.P2PKH{+hash}:
      do IO<String>:
        first : E.Octets <- Public.digest(Tx.to_bytes(Addr.p2pkh.prefix(net) <> hash))
        second : E.Octets <- Public.digest(Tx.to_bytes(first))
        return Addr.p2pkh.encode(net, hash, List.take(&2, Nat, second, 4n))
    case Addr.P2WPKH{hash}:
      IO.pure(String, Addr.segwit.encode(net, 0n, hash))
    case Addr.P2TR{key}:
      IO.pure(String, Addr.segwit.encode(net, 1n, key))

def line(row: I.Row, +net: Addr.Network, own: Bool) -> IO(Unit):
  I.Row{dst, value} = row
  do IO<Unit>:
    text : String <- address(net, dst)
    IO.print_err(I.output.line(text, value) ++ Bool.pick(String, own, "  change", ""))

def lines(outputs: List<&2, Tx.TxOut>, maps: List<&2, List<&2, P.Entry>>, +net: Addr.Network, +fp: E.Octets, +account: List<&2, Nat>) -> IO(Unit):
  match outputs maps:
    case Con{out, rest} Con{m, tail}:
      do IO<Unit>:
        row : I.Row <- Input.require(I.Row, I.row(out), "Unsupported output script")
        line(row, net, E.change(fp, account, m))
        lines(rest, tail, net, fp, account)
    case _ _:
      IO.pure(Unit, Unit{})

def package(p: P.Psbt, +net: Addr.Network, +fp: E.Octets, +account: List<&2, Nat>, id: String, network: String, saved: String) -> IO(Unit):
  P.Psbt{global, +ins, +outs} = p
  do IO<Unit>:
    +tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(P.Psbt{global, ins, outs}), "Missing unsigned transaction")
    computed : List<&2, E.Octets> <- ids(ins)
    Input.check(E.ready(tx, ins, outs, computed, fp, account), "Missing input evidence or a key outside the imported account")
    prev : List<&2, Tx.TxOut> <- Preflight.prevouts(ins)
    sum : Int.U64 <- Input.require(Int.U64, I.total(prev), "Invalid input sum")
    fee : Tx.Sats <- Bump.fee(Payment.halves(sum), Build.outputs(tx))
    IO.print_err("Plan " ++ id ++ " on Bitcoin " ++ network)
    lines(Build.outputs(tx), outs, net, fp, account)
    IO.print_err("Fee  " ++ Int.U64.show(I.amount(fee)) ++ " sat")
    IO.print(saved)

def origin(fields: List<&2, String>, +net: Addr.Network, +saved: String, id: String, network: String) -> IO(Unit):
  match fields:
    case [+text, _]:
      +source = String.drop(text, Bool.pick(Nat, String.starts_with(text, "tr(["), 4n, 6n))
      do IO<Unit>:
        fp : E.Octets <- Input.require(E.Octets, Decode.hex(String.take(source, 8n)), "Invalid stored fingerprint")
        steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read("m" ++ String.drop(source, 8n)), "Invalid stored origin")
        psbt : P.Psbt <- Input.require(P.Psbt, P.parse.base64(saved), "Invalid saved plan")
        package(psbt, net, fp, numbers(steps), id, network, saved)
    case _:
      IO.die(Unit, 1, "Invalid stored descriptor")

# Prints the saved PSBT for a signing device after it checks the evidence that the device needs.
def run(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    Tracking.schema(db)
    saved : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    +network : String <- Store.scalar(db, "SELECT network FROM plans WHERE id=?", [id])
    desc : String <- Store.scalar(db, "SELECT receive FROM descriptors JOIN plans USING(name) WHERE id=?", [id])
    Store.finish(db)
    +net : Addr.Network <- Build.network(network)
    origin(String.split(desc, ']'), net, saved, id, network)
