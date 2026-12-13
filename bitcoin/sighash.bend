# Signature messages for SegWit v0 (BIP143) and Taproot key path (BIP341), as raw and hashed pieces.
import Base
import ./tx.bend as Tx

# A piece of a signature message: octets as they are, or octets that the message holds as SHA-256 or double SHA-256.
type Piece is Data:
  Raw{octets: List<&2, Nat>}
  Hashed{octets: List<&2, Nat>}
  Hashed2{octets: List<&2, Nat>}

def at(-A: Data, xs: List<&2, A>, i: Nat) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{+x, t}:
      match i:
        case 0n:
          Some{x}
        case 1n+j:
          at(A, t, j)

def zeros(n: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      Con{0n, zeros(k)}

def pcat(xs: List<&2, Piece>, ys: List<&2, Piece>) -> List<&2, Piece>:
  List.append(&2, Piece, xs, ys)

def outpoints(xs: List<&2, Tx.TxIn>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Tx.TxIn{Tx.OutPoint{+txid, +vout}, +s, +q, +w}, t}:
      Tx.cat(Tx.cat(txid, Tx.le(4n, vout)), outpoints(t))

def sequences(xs: List<&2, Tx.TxIn>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Tx.TxIn{+p, +s, +q, +w}, t}:
      Tx.cat(Tx.le(4n, q), sequences(t))

def amount(a: Tx.Sats) -> List<&2, Nat>:
  match a:
    case Tx.Sats{+hi, +lo}:
      Tx.cat(Tx.le(4n, lo), Tx.le(4n, hi))

def amounts(ys: List<&2, Tx.TxOut>) -> List<&2, Nat>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{Tx.TxOut{+a, +s}, t}:
      Tx.cat(amount(a), amounts(t))

def scripts(ys: List<&2, Tx.TxOut>) -> List<&2, Nat>:
  match ys:
    case Nil{}:
      Nil{}
    case Con{Tx.TxOut{+a, +s}, t}:
      Tx.cat(Tx.varbytes(s), scripts(t))

# The ANYONECANPAY flag, 0x80.
def acp(+t: Nat) -> Bool:
  Nat.is_eq(Nat.mod(Nat.div(t, 128n), 2n), 1n)

# The output mode of a BIP143 type: 2 is NONE, 3 is SINGLE, anything else is ALL.
def base143(+t: Nat) -> Nat:
  Nat.mod(t, 32n)

def single(m: Maybe<&2, Tx.TxOut>) -> Maybe<&2, Piece>:
  match m:
    case None{}:
      None{}
    case Some{+o}:
      Some{Hashed{Tx.txout(o)}}

def single2(m: Maybe<&2, Tx.TxOut>) -> Maybe<&2, Piece>:
  match m:
    case None{}:
      None{}
    case Some{+o}:
      Some{Hashed2{Tx.txout(o)}}

def one(m: Maybe<&2, Piece>) -> Maybe<&2, List<&2, Piece>>:
  match m:
    case None{}:
      None{}
    case Some{+p}:
      Some{[p]}

# hashOutputs. SINGLE with no output at the input's index is refused.
def outs143(b: Nat, +outs: List<&2, Tx.TxOut>, +i: Nat) -> Maybe<&2, Piece>:
  match b:
    case 0n:
      Some{Hashed2{Tx.outs(outs)}}
    case 1n:
      Some{Hashed2{Tx.outs(outs)}}
    case 2n:
      Some{Raw{zeros(32n)}}
    case 3n:
      single2(at(Tx.TxOut, outs, i))
    case 4n+k:
      Some{Hashed2{Tx.outs(outs)}}

def bip143.go(m: Maybe<&2, Tx.TxIn>, o: Maybe<&2, Piece>, +acp: Bool, +b: Nat, +v: Nat, +ins: List<&2, Tx.TxIn>, +lt: Nat,
  +sc: List<&2, Nat>, +a: Tx.Sats, +t: Nat) -> Maybe<&2, List<&2, Piece>>:
  match m o:
    case None{} _:
      None{}
    case Some{+x} None{}:
      None{}
    case Some{Tx.TxIn{Tx.OutPoint{+txid, +vout}, +s, +q, +w}} Some{+op}:
      Some{[
        Raw{Tx.le(4n, v)},
        Bool.pick(Piece, acp, Raw{zeros(32n)}, Hashed2{outpoints(ins)}),
        Bool.pick(Piece, Bool.or(acp, Bool.or(Nat.is_eq(b, 2n), Nat.is_eq(b, 3n))), Raw{zeros(32n)}, Hashed2{sequences(ins)}),
        Raw{Tx.cat(txid, Tx.le(4n, vout))},
        Raw{Tx.varbytes(sc)},
        Raw{amount(a)},
        Raw{Tx.le(4n, q)},
        op,
        Raw{Tx.le(4n, lt)},
        Raw{Tx.le(4n, t)}]}

def bip143.b(+b: Nat, +tx: Tx.Tx, +i: Nat, +sc: List<&2, Nat>, +a: Tx.Sats, +t: Nat) -> Maybe<&2, List<&2, Piece>>:
  match tx:
    case Tx.Tx{+v, +ins, +outs, +lt}:
      bip143.go(at(Tx.TxIn, ins, i), outs143(b, outs, i), acp(t), b, v, ins, lt, sc, a, t)

# The BIP143 message for input i, which spends script_code sc holding amount a, signed with type t.
# None when input i is missing, or for SINGLE when output i is missing.
def bip143(+tx: Tx.Tx, +i: Nat, +sc: List<&2, Nat>, +a: Tx.Sats, +t: Nat) -> Maybe<&2, List<&2, Piece>>:
  bip143.b(base143(t), tx, i, sc, a, t)

# The type values BIP341 allows: 0x00 to 0x03 and 0x81 to 0x83.
def valid341(+t: Nat) -> Bool:
  Bool.or(Nat.is_lt(t, 4n), Bool.and(Nat.is_le(129n, t), Nat.is_le(t, 131n)))

# The annex part: the spend type and the hashed annex. An annex must start with 0x50.
type Ext is Data:
  Ext{spend: Nat, pieces: List<&2, Piece>}

def annex.of(a: List<&2, Nat>) -> Maybe<&2, Ext>:
  match a:
    case Con{80n, +t}:
      Some{Ext{1n, [Hashed{Tx.varbytes(Con{80n, t})}]}}
    case _:
      None{}

def annex(ax: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, Ext>:
  match ax:
    case None{}:
      Some{Ext{0n, Nil{}}}
    case Some{+a}:
      annex.of(a)

# sha_outputs, which comes before the input data.
def front341(b: Nat, +outs: List<&2, Tx.TxOut>) -> List<&2, Piece>:
  match b:
    case 0n:
      [Hashed{Tx.outs(outs)}]
    case 1n:
      [Hashed{Tx.outs(outs)}]
    case 2n:
      Nil{}
    case 3n:
      Nil{}
    case 4n+k:
      [Hashed{Tx.outs(outs)}]

# sha_single_output, which comes last. SINGLE with no output at the input's index is refused.
def back341(b: Nat, +outs: List<&2, Tx.TxOut>, +i: Nat) -> Maybe<&2, List<&2, Piece>>:
  match b:
    case 3n:
      one(single(at(Tx.TxOut, outs, i)))
    case _:
      Some{Nil{}}

def bip341.go(m: Maybe<&2, Tx.TxIn>, p: Maybe<&2, Tx.TxOut>, x: Maybe<&2, Ext>, k: Maybe<&2, List<&2, Piece>>, +acp: Bool, +b: Nat, +t: Nat,
  +v: Nat, +ins: List<&2, Tx.TxIn>, +outs: List<&2, Tx.TxOut>, +prevs: List<&2, Tx.TxOut>, +lt: Nat, +i: Nat) -> Maybe<&2, List<&2, Piece>>:
  match m p x k:
    case Some{Tx.TxIn{Tx.OutPoint{+txid, +vout}, +s, +q, +w}} Some{Tx.TxOut{+amt, +spk}} Some{Ext{+sp, +xp}} Some{+bk}:
      Some{pcat([Raw{[0n, t]}, Raw{Tx.le(4n, v)}, Raw{Tx.le(4n, lt)}],
        pcat(Bool.pick(List<&2, Piece>, acp, Nil{}, [Hashed{outpoints(ins)}, Hashed{amounts(prevs)}, Hashed{scripts(prevs)}, Hashed{sequences(ins)}]),
        pcat(front341(b, outs),
        pcat([Raw{[sp]}],
        pcat(Bool.pick(List<&2, Piece>, acp,
            [Raw{Tx.cat(Tx.cat(txid, Tx.le(4n, vout)), Tx.cat(amount(amt), Tx.cat(Tx.varbytes(spk), Tx.le(4n, q))))}],
            [Raw{Tx.le(4n, i)}]),
        pcat(xp, bk))))))}
    case _ _ _ _:
      None{}

def bip341.ok(ok: Bool, +acp: Bool, +b: Nat, +t: Nat, +v: Nat, +ins: List<&2, Tx.TxIn>, +outs: List<&2, Tx.TxOut>, +prevs: List<&2, Tx.TxOut>,
  +lt: Nat, +i: Nat, ax: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Piece>>:
  match ok:
    case True{}:
      bip341.go(at(Tx.TxIn, ins, i), at(Tx.TxOut, prevs, i), annex(ax), back341(b, outs, i), acp, b, t, v, ins, outs, prevs, lt, i)
    case False{}:
      None{}

def bip341.b(+b: Nat, +tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +t: Nat, ax: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Piece>>:
  match tx:
    case Tx.Tx{+v, +ins, +outs, +lt}:
      bip341.ok(Bool.and(valid341(t), Bool.or(acp(t), Nat.is_eq(Tx.count(Tx.TxIn, ins), Tx.count(Tx.TxOut, prevs)))),
        acp(t), b, t, v, ins, outs, prevs, lt, i, ax)

# The BIP341 key path message for input i with type t and optional annex ax, epoch octet first.
# prevs are the outputs the inputs spend, in input order. None when t is not a BIP341 type, when prevs
# does not match the inputs, when input i is missing, for SINGLE when output i is missing, or for a bad annex.
def bip341(+tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +t: Nat, ax: Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Piece>>:
  bip341.b(Nat.mod(t, 4n), tx, i, prevs, t, ax)
