import Base
import ../bitcoin/tx.bend as Tx
import ../decoding.bend as Decode

def Points() -> Data:
  List<&2, String>

type Rules is Data:
  Rules{frozen: Points, allowed: Maybe<&2, Points>}

def point(input: Tx.TxIn) -> String:
  Tx.TxIn{Tx.OutPoint{hash, index}, _, _, _} = input
  Decode.hex_encode(List.reverse(&2, Nat, hash)) ++ ":" ++ Nat.show(index)

def contains(xs: Points, +key: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{p, rest}:
      String.eq(p, key) || contains(rest, key)

def selected(allowed: Maybe<&2, Points>, key: String) -> Bool:
  match allowed:
    case None{}:
      True{}
    case Some{xs}:
      contains(xs, key)

def valid(inputs: List<&2, Tx.TxIn>, +rules: Rules) -> Bool:
  match inputs:
    case Nil{}:
      True{}
    case Con{input, tail}:
      Rules{frozen, allowed} = rules
      +key = point(input)
      Bool.not(contains(frozen, key)) && (selected(allowed, key) && valid(tail, rules))
