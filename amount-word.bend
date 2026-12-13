import Base
import ./amount.bend as D
import bend-kit-int@0.2.0.0/int.bend as Int

def width(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+p: 8n+width(p)

def join(n: Nat, -m: Nat, lo: Word(n), hi: Word(m)) -> Word(Nat.add(n, m)):
  match n lo:
    case 0n WNil{}:
      hi
    case 1n+p WCon{b, t}:
      WCon{b, join(p, m, t, hi)}

type Split<-n: Nat, -m: Nat> is Data:
  Pieces{lo: Word(n), hi: Word(m)}

def split.step(-n: Nat, -m: Nat, b: Bool, pieces: Split<n, m>) -> Split<1n+n, m>:
  Pieces{lo, hi} = pieces
  Pieces{WCon{b, lo}, hi}

def split(n: Nat, -m: Nat, w: Word(Nat.add(n, m))) -> Split<n, m>:
  match n w:
    case 0n _:
      Pieces{WNil{}, w}
    case 1n+p WCon{b, t}:
      split.step(p, m, b, split(p, m, t))

def octets.step(n: Nat, pieces: Split<8n, width(n)>, acc: D.Octets, k: Word(width(n)) -> D.Octets -> D.Octets) -> D.Octets:
  Pieces{lo, hi} = pieces
  k(hi, Word.to_nat(8n, lo) <> acc)

def octets(n: Nat, w: Word(width(n)), acc: D.Octets) -> D.Octets:
  match n:
    case 0n:
      acc
    case 1n+ +p:
      octets.step(p, split(8n, width(p), w), acc, hi => bytes => octets(p, hi, bytes))

def show(a: Int.U64) -> String:
  Int.U64{w} = a
  D.decimal(octets(8n, w, []))

def from_le(n: Nat, xs: D.Octets) -> Word(width(n)):
  match n xs:
    case 0n _:
      WNil{}
    case 1n+ +p Nil{}:
      Word.zero(width(1n+p))
    case 1n+ +p Con{b, rest}:
      join(8n, width(p), Int.Int.bits(8n, b), from_le(p, rest))

def le64(xs: D.Octets) -> Int.U64:
  Int.U64{from_le(8n, xs)}

def halves.u32(hi: U32, lo: U32) -> Int.U64:
  U32{high} = hi
  U32{low} = lo
  Int.U64{join(32n, 32n, low, high)}

def halves(hi: Nat, lo: Nat) -> Int.U64:
  halves.u32(U32.from_nat(hi), U32.from_nat(lo))
