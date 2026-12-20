import Base
import ../bitcoin/address.bend as Addr
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../bitcoin/sighash.bend as Sig
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

type Parent is Data:
  Witness{out: Maybe<&2, Tx.TxOut>}
  Full{hash: List<&2, Nat>, tx: Tx.Tx, witness: Maybe<&2, Tx.TxOut>}

type Funding is Data:
  Funding{prevs: List<&2, Tx.TxOut>, flags: List<&2, Bool>}

def Parents() -> Data: List<&2, Parent>
def Checked() -> Data: Result<&2, &2, String, Funding>

def agrees(w: Maybe<&2, Tx.TxOut>, out: Tx.TxOut) -> Bool:
  match w:
    case None{}: True{}
    case Some{o}: P.same(Tx.txout(o), Tx.txout(out))

def selected(same: Bool, selected: Maybe<&2, Tx.TxOut>, witness: Maybe<&2, Tx.TxOut>) -> Result<&2, &2, String, Tx.TxOut>:
  match same selected:
    case False{} _: Fail{"Wrong previous transaction"}
    case True{} None{}: Fail{"Missing previous output"}
    case True{} Some{+out}:
      Bool.pick(Result<&2, &2, String, Tx.TxOut>, agrees(witness, out), Done{out}, Fail{"Conflicting UTXO data"})

def prev(p: Parent, point: Tx.OutPoint, mainnet: Bool) -> Result<&2, &2, String, Tx.TxOut>:
  match p mainnet:
    case Witness{_} True{}: Fail{"Mainnet requires full previous transactions for every input"}
    case Witness{None{}} False{}: Fail{"Missing UTXO"}
    case Witness{Some{o}} False{}: Done{o}
    case Full{hash, Tx.Tx{_, _, outs, _}, w} _:
      Tx.OutPoint{id, i} = point
      selected(Addr.same(hash, id), Sig.at(Tx.TxOut, outs, i), w)

def full(p: Parent) -> Bool:
  match p:
    case Full{_, _, _}: True{}
    case Witness{_}: False{}

def cons(out: Tx.TxOut, flag: Bool, tail: Funding) -> Funding:
  Funding{os, fs} = tail
  Funding{out <> os, flag <> fs}

def step(seen: Set() & Bool, coinbase: Bool, key: String, point: Tx.OutPoint, +p: Parent, mainnet: Bool, next: Set() -> Checked) -> Checked:
  match seen coinbase:
    case (_, True{}) _: Fail{"Duplicate input"}
    case (_, False{}) True{}: Fail{"Coinbase input is not spendable"}
    case (checked, False{}) False{}:
      do Result<&2, &2, String, Funding>:
        out : Tx.TxOut <- prev(p, point, mainnet)
        result : Funding <- next(Set.add(checked, key))
        return cons(out, full(p), result)

def collect(ins: List<&2, Tx.TxIn>, parents: Parents, seen: Set(), +mainnet: Bool) -> Checked:
  match ins parents:
    case Nil{} Nil{}: Done{Funding{[], []}}
    case Con{Tx.TxIn{Tx.OutPoint{+id, +i}, _, _, _}, rest} Con{+p, tail}:
      +key = Bytes.to_hex(Tx.to_bytes(Tx.cat(id, Tx.le(4n, i))))
      coinbase = Nat.is_eq(i, 4294967295n) && P.same(id, Addr.zeros(32n))
      step(Set.has(seen, key), coinbase, key, Tx.OutPoint{id, i}, p, mainnet, next => collect(rest, tail, next, mainnet))
    case _ _: Fail{"Wrong input count"}
