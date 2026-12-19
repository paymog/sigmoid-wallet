import Base
import ./evidence.bend as E
import ./public.bend as Public
import ./store.bend as Store
import ./tracking.bend as Tracking
import ./build.bend as Build
import ./bump.bend as Bump
import ./preflight.bend as Preflight
import ./payment.bend as Payment
import ./psbt.bend as B
import ./multi.bend as M
import ./multikeys.bend as MK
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

def cosigner_key(spot: E.Spot, k: Nat, accounts: List<&2, MK.Account>) -> IO(B.Key):
  E.Spot{branch, index} = spot
  MK.key(k, accounts, branch, index)

# Each input must carry the script and key origins that the stored cosigner keys give at its branch and index.
def cosigned.inputs(ins: List<&2, Tx.TxIn>, maps: List<&2, List<&2, P.Entry>>, ids: List<&2, E.Octets>, +k: Nat, +n: Nat, +accounts: List<&2, MK.Account>) -> IO(Unit):
  match ins maps ids:
    case Nil{} Nil{} Nil{}:
      IO.pure(Unit, Unit{})
    case Con{x, xs} Con{+m, ms} Con{id, rest}:
      do IO<Unit>:
        spot : E.Spot <- Input.require(E.Spot, E.first(P.in.bip32_derivations(m)), "Missing cosigner key origin")
        +key : B.Key <- cosigner_key(spot, k, accounts)
        Input.check(E.cosigned_input(x, m, id, B.derivation(key, True{}), n, B.script(key)), "Missing input evidence or a key outside the multisig account")
        cosigned.inputs(xs, ms, rest, k, n, accounts)
    case _ _ _:
      IO.die(Unit, 1, "Missing input evidence or a key outside the multisig account")

def change_key(spot: E.Spot, k: Nat, accounts: List<&2, MK.Account>) -> IO(B.Key):
  E.Spot{branch, index} = spot
  do IO<B.Key>:
    Input.check(Nat.is_eq(branch, 1n), "An output claims the multisig account but is not its change")
    MK.key(k, accounts, 1n, index)

def cosigned.output(claimed: Bool, out: Tx.TxOut, +m: List<&2, P.Entry>, k: Nat, n: Nat, accounts: List<&2, MK.Account>) -> IO(Unit):
  match claimed:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        spot : E.Spot <- Input.require(E.Spot, E.first(P.out.bip32_derivations(m)), "An output claims the multisig account but is not its change")
        +key : B.Key <- change_key(spot, k, accounts)
        Input.check(E.cosigned_output(m, B.derivation(key, False{}), n, out, B.script(key)), "An output claims the multisig account but is not its change")

# An output with a key origin must be change of the multisig account.
def cosigned.outputs(outs: List<&2, Tx.TxOut>, maps: List<&2, List<&2, P.Entry>>, +k: Nat, +n: Nat, +accounts: List<&2, MK.Account>) -> IO(Unit):
  match outs maps:
    case Nil{} Nil{}:
      IO.pure(Unit, Unit{})
    case Con{out, rest} Con{+m, tail}:
      do IO<Unit>:
        cosigned.output(E.claims(P.out.bip32_derivations(m), P.out.tap_bip32_derivations(m)), out, m, k, n, accounts)
        cosigned.outputs(rest, tail, k, n, accounts)
    case _ _:
      IO.die(Unit, 1, "Output metadata mismatch")

def wsh(raw: E.Octets, value: Tx.Sats, +net: Addr.Network, own: Bool) -> IO(Unit):
  match raw:
    case Con{0n, Con{32n, +program}}:
      do IO<Unit>:
        Input.check(Nat.is_eq(Tx.len(program), 32n), "Unsupported output script")
        IO.print_err(I.output.line(Addr.segwit.encode(net, 0n, program), value) ++ Bool.pick(String, own, "  change", ""))
    case _:
      IO.die(Unit, 1, "Unsupported output script")

def shown(row: Maybe<&2, I.Row>, raw: E.Octets, value: Tx.Sats, net: Addr.Network, own: Bool) -> IO(Unit):
  match row:
    case Some{r}:
      line(r, net, own)
    case None{}:
      wsh(raw, value, net, own)

def lines.multi(outputs: List<&2, Tx.TxOut>, maps: List<&2, List<&2, P.Entry>>, +net: Addr.Network) -> IO(Unit):
  match outputs maps:
    case Con{Tx.TxOut{+value, +raw}, rest} Con{+m, tail}:
      do IO<Unit>:
        shown(I.row(Tx.TxOut{value, raw}), raw, value, net, E.claims(P.out.bip32_derivations(m), P.out.tap_bip32_derivations(m)))
        lines.multi(rest, tail, net)
    case _ _:
      IO.pure(Unit, Unit{})

def fingerprints(cs: List<&2, M.Cosigner>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{M.Cosigner{fp, _, _}, rest}:
      " " ++ fp ++ fingerprints(rest)

def package.multi(p: P.Psbt, +net: Addr.Network, +k: Nat, +accounts: List<&2, MK.Account>, signers: String, id: String, network: String, saved: String) -> IO(Unit):
  P.Psbt{global, +ins, +outs} = p
  +n = List.length(&2, MK.Account, accounts)
  do IO<Unit>:
    +tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(P.Psbt{global, ins, outs}), "Missing unsigned transaction")
    computed : List<&2, E.Octets> <- ids(ins)
    cosigned.inputs(Tx.inputs(tx), ins, computed, k, n, accounts)
    cosigned.outputs(Build.outputs(tx), outs, k, n, accounts)
    prev : List<&2, Tx.TxOut> <- Preflight.prevouts(ins)
    sum : Int.U64 <- Input.require(Int.U64, I.total(prev), "Invalid input sum")
    fee : Tx.Sats <- Bump.fee(Payment.halves(sum), Build.outputs(tx))
    IO.print_err("Plan " ++ id ++ " on Bitcoin " ++ network)
    IO.print_err("Multisig " ++ Nat.show(k) ++ " of " ++ Nat.show(n) ++ ":" ++ signers)
    lines.multi(Build.outputs(tx), outs, net)
    IO.print_err("Fee  " ++ Int.U64.show(I.amount(fee)) ++ " sat")
    IO.print(saved)

def multi(parsed: Maybe<&2, M.Parsed>, +net: Addr.Network, +saved: String, id: String, network: String) -> IO(Unit):
  match parsed:
    case None{}:
      IO.die(Unit, 1, "Invalid stored multisig descriptor")
    case Some{M.Parsed{k, +cs}}:
      do IO<Unit>:
        accounts : List<&2, MK.Account> <- MK.accounts(cs, net)
        psbt : P.Psbt <- Input.require(P.Psbt, P.parse.base64(saved), "Invalid saved plan")
        package.multi(psbt, net, k, accounts, fingerprints(cs), id, network, saved)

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

def export(multisig: Bool, +desc: String, net: Addr.Network, saved: String, id: String, network: String) -> IO(Unit):
  match multisig:
    case True{}:
      multi(M.parse(desc), net, saved, id, network)
    case False{}:
      origin(String.split(desc, ']'), net, saved, id, network)

# Prints the saved PSBT for a signing device after it checks the evidence that the device needs.
def run(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.open(file)
    Tracking.schema(db)
    saved : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    +network : String <- Store.scalar(db, "SELECT network FROM plans WHERE id=?", [id])
    +desc : String <- Store.scalar(db, "SELECT receive FROM descriptors JOIN plans USING(name) WHERE id=?", [id])
    Store.finish(db)
    +net : Addr.Network <- Build.network(network)
    export(String.starts_with(desc, "wsh("), desc, net, saved, id, network)
