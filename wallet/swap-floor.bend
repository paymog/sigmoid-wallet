import Base
import ../amount-word.bend as W
import ../amount-ratio.bend as Ratio
import bend-kit-int@0.2.0.0/int.bend as I

# Two extra bytes hold the full product before rounding up.
def minimum(+n: Nat, quote: Word(n), bps: Nat) -> Maybe<&2, Word(Nat.add(n, 16n))>:
  +width = Nat.add(n, 16n)
  Ratio.convert(width, W.join(n, 16n, quote, Word.zero(16n)), I.Int.bits(width, Nat.sub(10000n, bps)), I.Int.bits(width, 10000n))
