import Base
import ../input.bend as Input
import bend-kit-bitcoin@0.1.8.0/bitcoin.bend as Btc
import bend-kit-bitcoin@0.1.8.0/address.bend as Addr
import bend-kit-bitcoin@0.1.8.0/psbt.bend as P
import bend-kit-bitcoin@0.1.8.0/tx.bend as Tx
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

def collect(ins: List<&2, Tx.TxIn>, maps: List<&2, List<&2, P.Entry>>) -> IO(List<&2, Tx.TxOut>):
  match ins maps:
    case Nil{} Nil{}:
      IO.pure(List<&2, Tx.TxOut>, [])
    case Con{Tx.TxIn{point, _, _, _}, rest} Con{+m, tail}:
      do IO<List<&2, Tx.TxOut>>:
        o : Tx.TxOut <- prev(P.in.non_witness_utxo(m), P.in.witness_utxo(m), point)
        os : List<&2, Tx.TxOut> <- collect(rest, tail)
        return o <> os
    case _ _:
      IO.die(List<&2, Tx.TxOut>, 1, "Wrong input count")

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
  P.Psbt{_, maps, _} = p
  Tx.Tx{_, ins, +outs, _} = tx
  do IO<List<&2, Tx.TxOut>>:
    +prevs : List<&2, Tx.TxOut> <- collect(ins, maps)
    +paid : Int.U64 <- total(prevs, Int.U64.from_u32(0))
    +sent : Int.U64 <- total(outs, Int.U64.from_u32(0))
    Input.check(Int.U64.is_le(sent, paid), "Outputs exceed inputs")
    display(outs, net)
    IO.print_err("Fee (from PSBT): " ++ Int.U64.show(Int.U64.sub(paid, sent)) ++ " sat")
    return prevs
