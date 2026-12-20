import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import ../amount-word.bend as Amount
import ../bitcoin/tx.bend as Tx
import bend-kit-int@0.2.0.0/int.bend as Int

def units(a: Int.U64) -> Word(256n):
  Int.U64{w} = a
  Amount.join(64n, 192n, w, Word.zero(192n))


def hex_pair(pair: Nat & Nat, rest: String) -> String:
  (hi, lo) = pair
  SCon{Bytes.nibble(U32.from_nat(hi)), SCon{Bytes.nibble(U32.from_nat(lo)), rest}}

def hex(hash: List<&2, Nat>) -> String:
  match hash:
    case Nil{}: ""
    case b <> rest: hex_pair(Nat.divmod(b, 16n), hex(rest))

def text(hash: List<&2, Nat>, index: Nat) -> String:
  hex(List.reverse(&2, Nat, hash)) ++ (":" ++ Nat.show(index))

def outpoints(ins: List<&2, Tx.TxIn>) -> List<&2, String>:
  match ins:
    case Nil{}: []
    case Tx.TxIn{Tx.OutPoint{hash, index}, _, _, _} <> rest:
      text(hash, index) <> outpoints(rest)

def insert(+x: String, xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: [x]
    case +y <> +ys:
      Bool.pick(Unit -> List<&2, String>, String.is_le(x, y),
        _ => x <> y <> ys, _ => y <> insert(x, ys))(Unit{})

def sort(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}: []
    case x <> rest: insert(x, sort(rest))

def points(ins: List<&2, Tx.TxIn>) -> List<&2, String>:
  sort(outpoints(ins))

