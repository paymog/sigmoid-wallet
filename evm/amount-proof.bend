import Base
import ./review.bend as R
import ../amount-math.bend as M
import ../amount-proof.bend as D

# All byte sequences, including empty and 32 octets of 255.
law decimal_value:
  for +xs: M.Octets
  for valid: M.bounded(xs, 256n)
  {D.value(R.decimal(xs)) == Some{M.big(xs, 256n, 0n)} : Maybe<&2, Nat>}

def decimal_value(xs, valid):
  D.decimal(xs, valid)

law canonical_decimal:
  for xs: M.Octets
  D.canonical(R.decimal(xs))

def canonical_decimal(xs):
  D.decimal.canonical(xs)

law zero:
  {R.decimal([]) == "0" : String}

def zero():
  {==}
