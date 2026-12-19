import Base
import ../amount-word.bend as Amount
import ../input.bend as Input
import ./intent.bend as Intent
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/address.bend as Addr
import ./address.bend as Address
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../bitcoin/sighash.bend as Sig
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int

def compare(w: Maybe<&2, Tx.TxOut>, +out: Tx.TxOut) -> IO(Tx.TxOut):
  match w:
    case None{}:
      IO.pure(Tx.TxOut, out)
    case Some{o}:
      do IO<Tx.TxOut>:
        Input.check(P.same(Tx.txout(o), Tx.txout(out)), "Conflicting UTXO data")
        return out

def prev(full: Maybe<&2, Tx.Tx>, w: Maybe<&2, Tx.TxOut>, point: Tx.OutPoint, mainnet: Bool) -> IO(Tx.TxOut & Bool):
  match full point mainnet:
    case None{} Tx.OutPoint{_, _} True{}:
      IO.die(Tx.TxOut & Bool, 1, "Mainnet requires full previous transactions for every input")
    case None{} Tx.OutPoint{_, _} False{}:
      do IO<Tx.TxOut & Bool>:
        o : Tx.TxOut <- Input.require(Tx.TxOut, w, "Missing UTXO")
        return (o, False{})
    case Some{Tx.Tx{+v, +ins, +outs, +lock}} Tx.OutPoint{id, i} _:
      do IO<Tx.TxOut & Bool>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.txid(Tx.Tx{v, ins, outs, lock})
        hash : List<&2, Nat> <- IO.pass(List<&2, Nat>, Btc.digest.octets(r))
        Input.check(P.same(hash, id), "Wrong previous transaction")
        out : Tx.TxOut <- Input.require(Tx.TxOut, Sig.at(Tx.TxOut, outs, i), "Missing previous output")
        checked : Tx.TxOut <- compare(w, out)
        return (checked, True{})

def unique(r: Set() & Bool, key: String) -> IO(Set()):
  (seen, duplicate) = r
  do IO<Set()>:
    Input.check(Bool.not(duplicate), "Duplicate input")
    return Set.add(seen, key)

def collect.cons(head: Tx.TxOut & Bool, rest: List<&2, Tx.TxOut> & List<&2, Bool>) -> List<&2, Tx.TxOut> & List<&2, Bool>:
  (o, full) = head
  (os, flags) = rest
  (o <> os, full <> flags)

def collect(ins: List<&2, Tx.TxIn>, maps: List<&2, List<&2, P.Entry>>, seen: Set(), +mainnet: Bool) -> IO(List<&2, Tx.TxOut> & List<&2, Bool>):
  match ins maps:
    case Nil{} Nil{}:
      IO.pure(List<&2, Tx.TxOut> & List<&2, Bool>, ([], []))
    case Con{Tx.TxIn{Tx.OutPoint{+id, +i}, _, _, _}, rest} Con{+m, tail}:
      +key = Bytes.to_hex(Tx.to_bytes(Tx.cat(id, Tx.le(4n, i))))
      do IO<List<&2, Tx.TxOut> & List<&2, Bool>>:
        checked : Set() <- unique(Set.has(seen, key), key)
        Input.check(Bool.not(Nat.is_eq(i, 4294967295n) && P.same(id, Addr.zeros(32n))), "Coinbase input is not spendable")
        funding : Tx.TxOut & Bool <- prev(P.in.non_witness_utxo(m), P.in.witness_utxo(m), Tx.OutPoint{id, i}, mainnet)
        tail_result : List<&2, Tx.TxOut> & List<&2, Bool> <- collect(rest, tail, checked, mainnet)
        return collect.cons(funding, tail_result)
    case _ _:
      IO.die(List<&2, Tx.TxOut> & List<&2, Bool>, 1, "Wrong input count")

def fee.verified(flags: List<&2, Bool>) -> Bool:
  match flags:
    case Nil{}:
      True{}
    case Con{full, rest}:
      full && fee.verified(rest)

def address.p2pkh(+net: Addr.Network, +hash: List<&2, Nat>) -> IO(Maybe<&2, String>):
  do IO<Maybe<&2, String>>:
    sum : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.checksum(Addr.p2pkh.prefix(net) <> hash)
    checksum : List<&2, Nat> <- IO.pass(List<&2, Nat>, sum)
    return Address.p2pkh(net, hash, checksum)

def address(+net: Addr.Network, dst: Addr.Script) -> IO(Maybe<&2, String>):
  match dst:
    case Addr.P2PKH{hash}:
      address.p2pkh(net, hash)
    case Addr.P2WPKH{+hash}:
      IO.pure(Maybe<&2, String>, Address.witness(net, 0n, hash, Addr.P2WPKH{hash}))
    case Addr.P2TR{+key}:
      IO.pure(Maybe<&2, String>, Address.witness(net, 1n, key, Addr.P2TR{key}))

def display.row(r: Intent.Row, net: Addr.Network) -> IO(String):
  Intent.Row{dst, value} = r
  do IO<String>:
    checked : Maybe<&2, String> <- address(net, dst)
    +a : String <- Input.require(String, checked, "Bitcoin recipient address did not round trip")
    IO.print_err(Intent.output.line(a, value))
    return a

def round_trip(decoded: Maybe<&2, Addr.Witness>, program: List<&2, Nat>) -> Bool:
  match decoded:
    case Some{Addr.Witness{version, found}}:
      Nat.is_eq(version, 0n) && P.same(found, program)
    case None{}:
      False{}

# A P2WSH output is shown only when the signer reviews an enrolled multisig account.
def display.wsh(raw: List<&2, Nat>, value: Tx.Sats, +net: Addr.Network) -> IO(String):
  match raw:
    case Con{0n, Con{32n, +program}}:
      +text = Addr.segwit.encode(net, 0n, program)
      do IO<String>:
        Input.check(Nat.is_eq(Tx.len(program), 32n) && round_trip(Addr.segwit.decode(net, text), program), "Unsupported output script")
        IO.print_err(Intent.output.line(text, value))
        return text
    case _:
      IO.die(String, 1, "Unsupported output script")

def display.any(row: Maybe<&2, Intent.Row>, wsh: Bool, raw: List<&2, Nat>, value: Tx.Sats, net: Addr.Network) -> IO(String):
  match row wsh:
    case Some{r} _:
      display.row(r, net)
    case None{} True{}:
      display.wsh(raw, value, net)
    case None{} False{}:
      IO.die(String, 1, "Unsupported output script")

def display(outputs: List<&2, Tx.TxOut>, +net: Addr.Network, +wsh: Bool) -> IO(List<&2, String>):
  match outputs:
    case Nil{}:
      IO.pure(List<&2, String>, [])
    case Con{Tx.TxOut{+value, +raw}, rest}:
      do IO<List<&2, String>>:
        address : String <- display.any(Intent.row(Tx.TxOut{value, raw}), wsh, raw, value, net)
        tail : List<&2, String> <- display(rest, net, wsh)
        return address <> tail

def fee.label(net: Addr.Network, flags: List<&2, Bool>) -> String:
  match net:
    case Addr.Main{}:
      "Fee (verified against previous transactions): "
    case _:
      Bool.pick(String, fee.verified(flags), "Fee (from PSBT): ", "Fee estimate (unverified witness-only UTXO data): ")

def review.notice(net: Addr.Network) -> IO(Unit):
  match net:
    case Addr.Main{}:
      IO.print_err("Bitcoin mainnet: check every output. Change is not identified.")
    case _:
      IO.pure(Unit, Unit{})

type Details is Data:
  Details{reviewed: Intent.Reviewed, addresses: List<&2, String>, fee: Int.U64}

def reviewed(details: Details) -> Intent.Reviewed:
  Details{r, _, _} = details
  r

def finish(tx: Tx.Tx, +net: Addr.Network, checked: List<&2, Tx.TxOut> & List<&2, Bool>, wsh: Bool) -> IO(Details):
  (prevs, +flags) = checked
  do IO<Details>:
    +plan : Intent.Plan = Intent.Plan{tx, prevs}
    paid : Int.U64 <- Input.require(Int.U64, Intent.total(Intent.spent(plan)), "Amount out of range")
    sent : Int.U64 <- Input.require(Int.U64, Intent.total(Intent.outputs(plan)), "Amount out of range")
    +fee : Int.U64 <- Input.require(Int.U64, Intent.fee(paid, sent), "Outputs exceed inputs")
    review.notice(net)
    addresses : List<&2, String> <- display(Intent.outputs(plan), net, wsh)
    IO.print_err(fee.label(net, flags) ++ Amount.show(fee) ++ " sat")
    return Details{Intent.Reviewed{plan, flags}, addresses, fee}

def mainnet(net: Addr.Network) -> Bool:
  match net:
    case Addr.Main{}:
      True{}
    case _:
      False{}

def review(+p: P.Psbt, +tx: Tx.Tx, +net: Addr.Network, wsh: Bool) -> IO(Details):
  P.Psbt{_, maps, _} = p
  Tx.Tx{_, ins, +outs, _} = tx
  do IO<Details>:
    Input.check(Bool.not(mainnet(net)) || P.v0.only(p), "Mainnet PSBT v0 must not contain PSBT v2 transaction fields")
    Input.check(Nat.is_lt(0n, Tx.count(Tx.TxOut, outs)), "Transaction has no outputs")
    checked : List<&2, Tx.TxOut> & List<&2, Bool> <- collect(ins, maps, Set.new(), mainnet(net))
    finish(tx, net, checked, wsh)
