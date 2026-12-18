import Base
import ./intent.bend as I
import ./LAWS.bend as L
import ./PROOF.bend as Proof
import ../bitcoin/tx.bend as Tx
import ../bitcoin/address.bend as Addr
import ../bitcoin/sighash.bend as Sig

def Preimage() -> Data:
  Maybe<&2, List<&2, Sig.Piece>>

def spec(+v: Nat, +ins: List<&2, Tx.TxIn>, +outs: List<&2, Tx.TxOut>, +lock: Nat, +prevs: List<&2, Tx.TxOut>, +i: Nat, x: Tx.TxIn, +out: Tx.TxOut, key: I.Key) -> Preimage:
  match out key:
    case Tx.TxOut{a, +raw} I.Witness{+h}:
      Bool.pick(Preimage, Addr.same(raw, Addr.script(Addr.P2WPKH{h})), Some{L.all143(v, ins, x, outs, lock, h, Tx.TxOut{a, raw})}, None{})
    case Tx.TxOut{_, raw} I.Tap{output, t}:
      Bool.pick(Preimage, Addr.same(raw, Addr.script(Addr.P2TR{output})), Some{L.all341(v, ins, outs, lock, prevs, i, I.mode.byte(t))}, None{})

def choose(+ok: Bool, actual: Preimage, expected: Preimage, h: {actual == expected : Preimage}) ->
  {Bool.pick(Unit -> Preimage, ok, _ => actual, _ => None{})(Unit{}) == Bool.pick(Preimage, ok, expected, None{}) : Preimage}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

law reviewed_input:
  for +v: Nat
  for +ins: List<&2, Tx.TxIn>
  for +outs: List<&2, Tx.TxOut>
  for +lock: Nat
  for +prevs: List<&2, Tx.TxOut>
  for +i: Nat
  for +x: Tx.TxIn
  for +out: Tx.TxOut
  for +key: I.Key
  for +current: {Sig.at(Tx.TxIn, ins, i) == Some{x} : Maybe<&2, Tx.TxIn>}
  for +spent: {Sig.at(Tx.TxOut, prevs, i) == Some{out} : Maybe<&2, Tx.TxOut>}
  for count: {Tx.count(Tx.TxIn, ins) == Tx.count(Tx.TxOut, prevs) : Nat}
  {I.preimage(I.Plan{Tx.Tx{v, ins, outs, lock}, prevs}, i, key) == spec(v, ins, outs, lock, prevs, i, x, out, key) : Preimage}

def reviewed_input(v, ins, outs, lock, prevs, i, x, out, key, current, spent, count):
  match out key:
    case Tx.TxOut{+a, +raw} I.Witness{+h}:
      +p : I.Plan = I.Plan{Tx.Tx{v, ins, outs, lock}, prevs}
      +o : Tx.TxOut = Tx.TxOut{a, raw}
      %Equal.sym(Maybe<&2, Tx.TxOut>, Sig.at(Tx.TxOut, prevs, i), Some{o}, spent) :
        {I.commitment(I.selected(_, p, i), I.Witness{h}) == spec(v, ins, outs, lock, prevs, i, x, o, I.Witness{h}) : Preimage}
      choose(Addr.same(raw, Addr.script(Addr.P2WPKH{h})), I.bip143(I.Spend{p, i, o}, h), Some{L.all143(v, ins, x, outs, lock, h, o)}, L.segwit_all(v, ins, outs, lock, prevs, i, x, o, h, current, spent))
    case Tx.TxOut{+a, +raw} I.Tap{+output, +t}:
      +p : I.Plan = I.Plan{Tx.Tx{v, ins, outs, lock}, prevs}
      +o : Tx.TxOut = Tx.TxOut{a, raw}
      %Equal.sym(Maybe<&2, Tx.TxOut>, Sig.at(Tx.TxOut, prevs, i), Some{o}, spent) :
        {I.commitment(I.selected(_, p, i), I.Tap{output, t}) == spec(v, ins, outs, lock, prevs, i, x, o, I.Tap{output, t}) : Preimage}
      choose(Addr.same(raw, Addr.script(Addr.P2TR{output})), I.bip341(I.Spend{p, i, o}, t), Some{L.all341(v, ins, outs, lock, prevs, i, I.mode.byte(t))}, L.taproot_all(v, ins, outs, lock, prevs, i, x, o, t, current, spent, count))
