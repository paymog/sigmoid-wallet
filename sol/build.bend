import Base
import ./message.bend as M
import ../bitcoin/bip32.bend as Bip
import ./intent.bend as Intent
import ../amount-word.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int

def Bytes() -> Data:
  List<&2, Nat>

def little(value: Int.U64) -> Bytes:
  Int.U64{word} = value
  List.reverse(&2, Nat, Amount.octets(8n, word, []))

def Rows() -> Data: List<&2, M.Transfer>
def Keys() -> Data: List<&2, Bytes>

def units(bytes: Bytes) -> Word(64n): Amount.from_le(8n, bytes)

def add(w: Word(64n), rest: Maybe<&2, Word(64n)>) -> Maybe<&2, Word(64n)>:
  match rest:
    case None{}: None{}
    case Some{other}: Int.Int.checked(64n, Int.Int.add_ov(64n, False{}, w, other))

def total(rows: Rows) -> Maybe<&2, Word(64n)>:
  match rows:
    case Nil{}: Some{Word.zero(64n)}
    case M.Transfer{_, le} <> tail: add(units(le), total(tail))

# The SDK orders unsigned writable keys by raw bytes, not by first use or base58 text.
def insert(+key: Bytes, keys: Keys) -> Keys:
  match keys:
    case Nil{}: [key]
    case +k <> +tail:
      Bool.pick(Unit -> Keys, M.same(key, k), _ => k <> tail,
        _ => Bool.pick(Unit -> Keys, Bip.lt.be(key, k), _ => key <> k <> tail, _ => k <> insert(key, tail))(Unit{}))(Unit{})

def recipients(rows: Rows) -> Keys:
  match rows:
    case Nil{}: []
    case M.Transfer{key, _} <> tail: insert(key, recipients(tail))

def index(keys: Keys, +key: Bytes) -> Nat:
  match keys:
    case Nil{}: 0n
    case k <> tail: Bool.pick(Unit -> Nat, M.same(k, key), _ => 1n, _ => 1n+index(tail, key))(Unit{})

def transfers(rows: Rows, +keys: Keys, +system: Nat, end: Bytes) -> Bytes:
  match rows:
    case Nil{}: end
    case M.Transfer{key, le} <> tail:
      Intent.transfer.bytes(system, index(keys, key), le, transfers(tail, keys, system, end))

def accounts(keys: Keys, rest: Bytes) -> Bytes:
  match keys:
    case Nil{}: rest
    case k <> tail: List.append(&2, Nat, k, accounts(tail, rest))

def unsigned(message: Bytes) -> Bytes:
  1n <> List.append(&2, Nat, List.replicate(Nat, 64n, 0n), message)

def scope(mainnet: Bool) -> String:
  Bool.pick(String, mainnet, "sol:mainnet", "sol:devnet")
