import Base
import ../amount-word.bend as Amount
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

type Plan is Data:
  Plan{tx: Tx.Tx, prevs: List<&2, Tx.TxOut>}

type Reviewed is Data:
  Reviewed{plan: Plan, full: List<&2, Bool>}

type Choice is Data:
  Skip{}
  Refuse{}
  Owned{tap: Bool, pub: List<&2, Nat>, path: List<&2, Bip.Step>}

type Coverage is Data:
  Coverage{segwit: Bool, unverified_skip: Bool}

def coverage(c: Coverage, choice: Choice, full: Bool) -> Coverage:
  match c choice full:
    case Coverage{w, _} Skip{} False{}:
      Coverage{w, True{}}
    case Coverage{_, foreign} Owned{False{}, _, _} _:
      Coverage{True{}, foreign}
    case _ _ _:
      c

def safe(c: Coverage) -> Bool:
  Coverage{segwit, unverified_skip} = c
  Bool.not(segwit && unverified_skip)

def amount(s: Tx.Sats) -> Int.U64:
  Tx.Sats{+hi, +lo} = s
  Amount.halves(hi, lo)

def max.money() -> Int.U64:
  Int.U64.mul(Int.U64.from_u32(21000000), Int.U64.from_u32(100000000))

def total.next(ok: Bool, +value: Int.U64) -> Maybe<&2, Int.U64>:
  match ok:
    case True{}:
      Some{value}
    case False{}:
      None{}

# Recompute the constant instead of carrying a fourth live Word64 (bendlang/bend#1069).
def total.go(xs: List<&2, Tx.TxOut>, ok: Bool, +sum: Int.U64) -> Maybe<&2, Int.U64>:
  match xs ok:
    case _ False{}:
      None{}
    case Nil{} True{}:
      Some{sum}
    case Con{Tx.TxOut{v, _}, rest} True{}:
      +a = amount(v)
      total.go(rest, Int.U64.is_le(a, Int.U64.sub(max.money(), sum)), Int.U64.add(sum, a))

def total(xs: List<&2, Tx.TxOut>) -> Maybe<&2, Int.U64>:
  total.go(xs, True{}, Int.U64.from_u32(0))

def fee(+paid: Int.U64, +sent: Int.U64) -> Maybe<&2, Int.U64>:
  total.next(Int.U64.is_le(sent, paid), Int.U64.sub(paid, sent))

type Row is Data:
  Row{dst: Addr.Script, value: Tx.Sats}

def row.checked(ok: Bool, row: Row) -> Maybe<&2, Row>:
  match ok:
    case True{}:
      Some{row}
    case False{}:
      None{}

def row.from(s: Maybe<&2, Addr.Script>, +a: Tx.Sats, raw: List<&2, Nat>) -> Maybe<&2, Row>:
  match s:
    case None{}:
      None{}
    case Some{+dst}:
      row.checked(Addr.same(raw, Addr.script(dst)), Row{dst, a})

def row(out: Tx.TxOut) -> Maybe<&2, Row>:
  Tx.TxOut{a, +raw} = out
  row.from(Addr.script.of(raw), a, raw)

def output.line(a: String, value: Tx.Sats) -> String:
  a ++ "  " ++ Amount.show(amount(value)) ++ " sat"

def outputs(p: Plan) -> List<&2, Tx.TxOut>:
  Plan{Tx.Tx{_, _, outs, _}, _} = p
  outs

def spent(p: Plan) -> List<&2, Tx.TxOut>:
  Plan{_, prevs} = p
  prevs

type Spend is Data:
  Spend{plan: Plan, index: Nat, prev: Tx.TxOut}

def selected(prev: Maybe<&2, Tx.TxOut>, plan: Plan, i: Nat) -> Maybe<&2, Spend>:
  match prev:
    case None{}:
      None{}
    case Some{out}:
      Some{Spend{plan, i, out}}

def input(+p: Plan, +i: Nat) -> Maybe<&2, Spend>:
  selected(Sig.at(Tx.TxOut, spent(p), i), p, i)

def matches(s: Spend, expected: Addr.Script) -> Bool:
  Spend{_, _, Tx.TxOut{_, raw}} = s
  Addr.same(raw, Addr.script(expected))

type Mode is Data:
  Default{}
  All{}

def mode.explicit(all: Bool, default: Bool) -> Maybe<&2, Mode>:
  match all default:
    case True{} _:
      Some{All{}}
    case False{} True{}:
      Some{Default{}}
    case False{} False{}:
      None{}

def mode(tap: Bool, t: Maybe<&2, Nat>) -> Maybe<&2, Mode>:
  match t:
    case None{}:
      Some{Bool.pick(Mode, tap, Default{}, All{})}
    case Some{+raw}:
      mode.explicit(Nat.is_eq(raw, 1n), tap && Nat.is_eq(raw, 0n))

def mode.byte(t: Mode) -> Nat:
  match t:
    case Default{}:
      0n
    case All{}:
      1n

def bip143(s: Spend, key_hash: List<&2, Nat>) -> Maybe<&2, List<&2, Sig.Piece>>:
  Spend{Plan{tx, _}, i, Tx.TxOut{value, _}} = s
  Sig.bip143(tx, i, Addr.script(Addr.P2PKH{key_hash}), value, 1n)

def bip341(s: Spend, t: Mode) -> Maybe<&2, List<&2, Sig.Piece>>:
  Spend{Plan{tx, prevs}, i, _} = s
  Sig.bip341(tx, i, prevs, mode.byte(t), None{})

type Key is Data:
  Witness{hash: List<&2, Nat>}
  Tap{output: List<&2, Nat>, mode: Mode}

def commitment(s: Maybe<&2, Spend>, key: Key) -> Maybe<&2, List<&2, Sig.Piece>>:
  match s key:
    case None{} _:
      None{}
    case Some{+spend} Witness{+h}:
      Bool.pick(Unit -> Maybe<&2, List<&2, Sig.Piece>>, matches(spend, Addr.P2WPKH{h}), _ => bip143(spend, h), _ => None{})(Unit{})
    case Some{+spend} Tap{output, t}:
      Bool.pick(Unit -> Maybe<&2, List<&2, Sig.Piece>>, matches(spend, Addr.P2TR{output}), _ => bip341(spend, t), _ => None{})(Unit{})

def preimage(p: Plan, i: Nat, key: Key) -> Maybe<&2, List<&2, Sig.Piece>>:
  commitment(input(p, i), key)
