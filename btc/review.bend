import Base
import ../input.bend as Input
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/address.bend as Addr
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int

def amount(s: Tx.Sats) -> Int.U64:
  Tx.Sats{+hi, +lo} = s
  Int.U64.or(Int.U64.shl(Int.U64.from_nat(hi), 32n), Int.U64.from_nat(lo))

def total(xs: List<&2, Tx.TxOut>, +sum: Int.U64) -> IO(Int.U64):
  match xs:
    case Nil{}:
      IO.pure(Int.U64, sum)
    case Con{Tx.TxOut{v, _}, rest}:
      +max = Int.U64.mul(Int.U64.from_u32(21000000), Int.U64.from_u32(100000000))
      +value = amount(v)
      do IO<Int.U64>:
        Input.check(Int.U64.is_le(value, Int.U64.sub(max, sum)), "Amount out of range")
        total(rest, Int.U64.add(sum, value))

def compare(w: Maybe<&2, Tx.TxOut>, +out: Tx.TxOut) -> IO(Tx.TxOut):
  match w:
    case None{}:
      IO.pure(Tx.TxOut, out)
    case Some{o}:
      do IO<Tx.TxOut>:
        Input.check(P.same(Tx.txout(o), Tx.txout(out)), "Conflicting UTXO data")
        return out

def prev(full: Maybe<&2, Tx.Tx>, w: Maybe<&2, Tx.TxOut>, point: Tx.OutPoint) -> IO(Tx.TxOut):
  match full point:
    case None{} Tx.OutPoint{_, _}:
      Input.require(Tx.TxOut, w, "Missing UTXO")
    case Some{Tx.Tx{+v, +ins, +outs, +lock}} Tx.OutPoint{id, i}:
      do IO<Tx.TxOut>:
        r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.txid(Tx.Tx{v, ins, outs, lock})
        hash : List<&2, Nat> <- IO.pass(List<&2, Nat>, Btc.digest.octets(r))
        Input.check(P.same(hash, id), "Wrong previous transaction")
        out : Tx.TxOut <- Input.require(Tx.TxOut, List.get(&2, Tx.TxOut, outs, i), "Missing previous output")
        compare(w, out)

def unique(r: Set() & Bool, key: String) -> IO(Set()):
  (seen, duplicate) = r
  do IO<Set()>:
    Input.check(Bool.not(duplicate), "Duplicate input")
    return Set.add(seen, key)

def collect(ins: List<&2, Tx.TxIn>, maps: List<&2, List<&2, P.Entry>>, seen: Set()) -> IO(List<&2, Tx.TxOut>):
  match ins maps:
    case Nil{} Nil{}:
      IO.pure(List<&2, Tx.TxOut>, [])
    case Con{Tx.TxIn{Tx.OutPoint{+id, +i}, _, _, _}, rest} Con{+m, tail}:
      +key = Bytes.to_hex(Tx.to_bytes(Tx.cat(id, Tx.le(4n, i))))
      do IO<List<&2, Tx.TxOut>>:
        checked : Set() <- unique(Set.has(seen, key), key)
        Input.check(Bool.not(Nat.is_eq(i, 4294967295n) && P.same(id, Addr.zeros(32n))), "Coinbase input is not spendable")
        o : Tx.TxOut <- prev(P.in.non_witness_utxo(m), P.in.witness_utxo(m), Tx.OutPoint{id, i})
        os : List<&2, Tx.TxOut> <- collect(rest, tail, checked)
        return o <> os
    case _ _:
      IO.die(List<&2, Tx.TxOut>, 1, "Wrong input count")

def fee.verified(maps: List<&2, List<&2, P.Entry>>) -> Bool:
  match maps:
    case Nil{}:
      True{}
    case Con{m, rest}:
      P.has(m, [0n]) && fee.verified(rest)

def display(outputs: List<&2, Tx.TxOut>, +net: Addr.Network) -> IO(Unit):
  match outputs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{Tx.TxOut{v, script}, rest}:
      do IO<Unit>:
        s : Addr.Script <- Input.require(Addr.Script, Addr.script.of(script), "Unsupported output script")
        a : String <- IO.try(String, Btc.address(net, s))
        IO.print_err(a ++ "  " ++ Int.U64.show(amount(v)) ++ " sat")
        display(rest, net)

def review(p: P.Psbt, tx: Tx.Tx, net: Addr.Network) -> IO(List<&2, Tx.TxOut>):
  P.Psbt{_, +maps, _} = p
  Tx.Tx{_, ins, +outs, _} = tx
  do IO<List<&2, Tx.TxOut>>:
    Input.check(Nat.is_lt(0n, Tx.count(Tx.TxOut, outs)), "Transaction has no outputs")
    +prevs : List<&2, Tx.TxOut> <- collect(ins, maps, Set.new())
    +paid : Int.U64 <- total(prevs, Int.U64.from_u32(0))
    +sent : Int.U64 <- total(outs, Int.U64.from_u32(0))
    Input.check(Int.U64.is_le(sent, paid), "Outputs exceed inputs")
    display(outs, net)
    label : String = Bool.pick(String, fee.verified(maps), "Fee (from PSBT): ", "Fee estimate (unverified witness-only UTXO data): ")
    IO.print_err(label ++ Int.U64.show(Int.U64.sub(paid, sent)) ++ " sat")
    return prevs
