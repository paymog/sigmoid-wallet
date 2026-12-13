import Base
import ./intent.bend as Intent
import ../bitcoin/address.bend as Addr
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

def sat.bytes(a: Tx.Sats) -> List<&2, Nat>:
  Tx.Sats{hi, lo} = a
  Tx.cat(Tx.le(4n, lo), Tx.le(4n, hi))

def output.bytes(o: Tx.TxOut) -> List<&2, Nat>:
  Tx.TxOut{Tx.Sats{hi, lo}, raw} = o
  Tx.cat(Tx.le(4n, lo), Tx.cat(Tx.le(4n, hi), Tx.varbytes(raw)))

def outputs.bytes(xs: List<&2, Tx.TxOut>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      []
    case Con{o, rest}:
      Tx.cat(output.bytes(o), outputs.bytes(rest))

def amounts.bytes(xs: List<&2, Tx.TxOut>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      []
    case Con{Tx.TxOut{a, _}, rest}:
      Tx.cat(sat.bytes(a), amounts.bytes(rest))

def scripts.bytes(xs: List<&2, Tx.TxOut>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      []
    case Con{Tx.TxOut{_, raw}, rest}:
      Tx.cat(Tx.varbytes(raw), scripts.bytes(rest))

def recover(row: Maybe<&2, Intent.Row>) -> Maybe<&2, Tx.TxOut>:
  match row:
    case None{}:
      None{}
    case Some{Intent.Row{dst, value}}:
      Some{Tx.TxOut{value, Addr.script(dst)}}

def canonical(script: Maybe<&2, Addr.Script>, value: Tx.Sats, +raw: List<&2, Nat>) -> Maybe<&2, Tx.TxOut>:
  match script:
    case None{}:
      None{}
    case Some{dst}:
      Bool.pick(Maybe<&2, Tx.TxOut>, Addr.same(raw, Addr.script(dst)), Some{Tx.TxOut{value, raw}}, None{})

law displayed_output:
  for +a: Tx.Sats
  for +raw: List<&2, Nat>
  {recover(Intent.row(Tx.TxOut{a, raw})) == canonical(Addr.script.of(raw), a, raw) : Maybe<&2, Tx.TxOut>}

def SpendMatches(s: Intent.Spend, expected: Addr.Script) -> Type:
  Intent.Spend{_, _, Tx.TxOut{_, raw}} = s
  {raw == Addr.script(expected) : List<&2, Nat>}

# The ownership check binds the spent script to the key-derived destination, not just to its address label.
law spent_script:
  for +s: Intent.Spend
  for +dst: Addr.Script
  for ok: {Intent.matches(s, dst) == True{} : Bool}
  SpendMatches(s, dst)

# The vout check on a full previous transaction selects exactly the output at that position.
law funding_output:
  for +prefix: List<&2, Tx.TxOut>
  for +prev: Tx.TxOut
  for +suffix: List<&2, Tx.TxOut>
  {Sig.at(Tx.TxOut, List.append(&2, Tx.TxOut, prefix, Con{prev, suffix}), Tx.count(Tx.TxOut, prefix)) == Some{prev} : Maybe<&2, Tx.TxOut>}

# Signing selects the same ordered previous output that participates in the reviewed fee.
law selected_previous:
  for +tx: Tx.Tx
  for +prefix: List<&2, Tx.TxOut>
  for +prev: Tx.TxOut
  for +suffix: List<&2, Tx.TxOut>
  {Intent.input(Intent.Plan{tx, List.append(&2, Tx.TxOut, prefix, Con{prev, suffix})}, Tx.count(Tx.TxOut, prefix)) ==
    Some{Intent.Spend{Intent.Plan{tx, List.append(&2, Tx.TxOut, prefix, Con{prev, suffix})}, Tx.count(Tx.TxOut, prefix), prev}} : Maybe<&2, Intent.Spend>}

def pieces143(+v: Nat, +ins: List<&2, Tx.TxIn>, x: Tx.TxIn, outs: List<&2, Nat>, +lock: Nat, +hash: List<&2, Nat>, prev: Tx.TxOut) -> List<&2, Sig.Piece>:
  Tx.TxIn{Tx.OutPoint{id, n}, _, seq, _} = x
  Tx.TxOut{a, _} = prev
  [Sig.Raw{Tx.le(4n, v)}, Sig.Hashed2{Sig.outpoints(ins)}, Sig.Hashed2{Sig.sequences(ins)},
    Sig.Raw{Tx.cat(id, Tx.le(4n, n))}, Sig.Raw{Tx.varbytes(Tx.cat([118n, 169n, 20n], Tx.cat(hash, [136n, 172n])))},
    Sig.Raw{sat.bytes(a)}, Sig.Raw{Tx.le(4n, seq)}, Sig.Hashed2{outs},
    Sig.Raw{Tx.le(4n, lock)}, Sig.Raw{[1n, 0n, 0n, 0n]}]

def all143(v: Nat, ins: List<&2, Tx.TxIn>, x: Tx.TxIn, outs: List<&2, Tx.TxOut>, lock: Nat, hash: List<&2, Nat>, prev: Tx.TxOut) -> List<&2, Sig.Piece>:
  pieces143(v, ins, x, outputs.bytes(outs), lock, hash, prev)

def pieces341(+v: Nat, +ins: List<&2, Tx.TxIn>, outs: List<&2, Nat>, +lock: Nat, amounts: List<&2, Nat>, scripts: List<&2, Nat>, +i: Nat, +t: Nat) -> List<&2, Sig.Piece>:
  [Sig.Raw{[0n, t]}, Sig.Raw{Tx.le(4n, v)}, Sig.Raw{Tx.le(4n, lock)}, Sig.Hashed{Sig.outpoints(ins)},
    Sig.Hashed{amounts}, Sig.Hashed{scripts}, Sig.Hashed{Sig.sequences(ins)}, Sig.Hashed{outs},
    Sig.Raw{[0n]}, Sig.Raw{Tx.le(4n, i)}]

def all341(v: Nat, ins: List<&2, Tx.TxIn>, outs: List<&2, Tx.TxOut>, lock: Nat, +prevs: List<&2, Tx.TxOut>, i: Nat, t: Nat) -> List<&2, Sig.Piece>:
  pieces341(v, ins, outputs.bytes(outs), lock, amounts.bytes(prevs), scripts.bytes(prevs), i, t)

# BIP143 ALL commits all reviewed outputs and the selected previous amount, not the other previous amounts.
law segwit_all:
  for +v: Nat
  for +ins: List<&2, Tx.TxIn>
  for +outs: List<&2, Tx.TxOut>
  for +lock: Nat
  for +prevs: List<&2, Tx.TxOut>
  for +i: Nat
  for +x: Tx.TxIn
  for +out: Tx.TxOut
  for +hash: List<&2, Nat>
  for current: {Sig.at(Tx.TxIn, ins, i) == Some{x} : Maybe<&2, Tx.TxIn>}
  for spent: {Sig.at(Tx.TxOut, prevs, i) == Some{out} : Maybe<&2, Tx.TxOut>}
  {Intent.bip143(Intent.Spend{Intent.Plan{Tx.Tx{v, ins, outs, lock}, prevs}, i, out}, hash) == Some{all143(v, ins, x, outs, lock, hash, out)} : Maybe<&2, List<&2, Sig.Piece>>}

# The epoch, type, all reviewed outputs, and every spent amount and script reach the Taproot preimage.
law taproot_all:
  for +v: Nat
  for +ins: List<&2, Tx.TxIn>
  for +outs: List<&2, Tx.TxOut>
  for +lock: Nat
  for +prevs: List<&2, Tx.TxOut>
  for +i: Nat
  for +x: Tx.TxIn
  for +out: Tx.TxOut
  for +mode: Intent.Mode
  for current: {Sig.at(Tx.TxIn, ins, i) == Some{x} : Maybe<&2, Tx.TxIn>}
  for spent: {Sig.at(Tx.TxOut, prevs, i) == Some{out} : Maybe<&2, Tx.TxOut>}
  for count: {Tx.count(Tx.TxIn, ins) == Tx.count(Tx.TxOut, prevs) : Nat}
  {Intent.bip341(Intent.Spend{Intent.Plan{Tx.Tx{v, ins, outs, lock}, prevs}, i, out}, mode) == Some{all341(v, ins, outs, lock, prevs, i, Intent.mode.byte(mode))} : Maybe<&2, List<&2, Sig.Piece>>}

def sum(xs: List<&2, Tx.TxOut>, acc: Int.U64) -> Int.U64:
  match xs:
    case Nil{}:
      acc
    case Con{Tx.TxOut{Tx.Sats{hi, lo}, _}, rest}:
      sum(rest, Int.U64.add(acc, Int.U64.or(Int.U64.shl(Int.U64.from_nat(hi), 32n), Int.U64.from_nat(lo))))

def fits(xs: List<&2, Tx.TxOut>, +max: Int.U64, +acc: Int.U64) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Tx.TxOut{Tx.Sats{hi, lo}, _}, rest}:
      +v = Int.U64.or(Int.U64.shl(Int.U64.from_nat(hi), 32n), Int.U64.from_nat(lo))
      Bool.and(Int.U64.is_le(v, Int.U64.sub(max, acc)), fits(rest, max, Int.U64.add(acc, v)))

def bounded(+xs: List<&2, Tx.TxOut>, max: Int.U64, +acc: Int.U64) -> Maybe<&2, Int.U64>:
  Bool.pick(Maybe<&2, Int.U64>, fits(xs, max, acc), Some{sum(xs, acc)}, None{})

law reviewed_total:
  for +xs: List<&2, Tx.TxOut>
  for +acc: Int.U64
  {Intent.total.go(xs, True{}, acc) == bounded(xs, Intent.max.money(), acc) : Maybe<&2, Int.U64>}

# A fee printed after both bounded totals and the underflow guard is their difference.
law reviewed_fee:
  for +p: Intent.Plan
  for +paid: Int.U64
  for +sent: Int.U64
  for a: {Intent.total(Intent.spent(p)) == Some{paid} : Maybe<&2, Int.U64>}
  for b: {Intent.total(Intent.outputs(p)) == Some{sent} : Maybe<&2, Int.U64>}
  {Intent.fee(paid, sent) == Bool.pick(Maybe<&2, Int.U64>, Int.U64.is_le(sent, paid),
    Some{Int.U64.sub(sum(Intent.spent(p), Int.U64.from_u32(0)), sum(Intent.outputs(p), Int.U64.from_u32(0)))}, None{}) : Maybe<&2, Int.U64>}

def signs.segwit(choice: Intent.Choice) -> Bool:
  match choice:
    case Intent.Owned{False{}, _, _}:
      True{}
    case _:
      False{}

def skipped.unverified(choice: Intent.Choice, full: Bool) -> Bool:
  match choice:
    case Intent.Skip{}:
      Bool.not(full)
    case _:
      False{}

# The signer's fold records exactly the inputs it signs with BIP143 and skips without a checked previous transaction.
law coverage_step:
  for +segwit: Bool
  for +unverified: Bool
  for +choice: Intent.Choice
  for +full: Bool
  {Intent.coverage(Intent.Coverage{segwit, unverified}, choice, full) ==
    Intent.Coverage{Bool.or(signs.segwit(choice), segwit), Bool.or(skipped.unverified(choice, full), unverified)} : Intent.Coverage}

# Either class is safe in isolation. Their coexistence refuses the entire signing request.
law coverage_gate:
  for +segwit: Bool
  for +unverified: Bool
  {Intent.safe(Intent.Coverage{segwit, unverified}) == Bool.or(Bool.not(segwit), Bool.not(unverified)) : Bool}
