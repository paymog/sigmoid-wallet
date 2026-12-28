import Base
import ./typed-json.bend as J
import ./typed-schema.bend as S
import ./typed.bend as T
import ../preimage.bend as P
import ../keys.bend as Keys
import ../derivation-key.bend as Key
import ../input.bend as Input
import ../decoding.bend as D
import ../bitcoin/tx.bend as Tx
import bend-kit-files@0.5.0.0/files.bend as Files
import bend-kit-bytes@0.3.3.3/bytes.bend as B

def checks(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}: IO.pure(Unit, Unit{})
    case +s <> rest:
      do IO<Unit>:
        +lower : String = D.hex_text(s)
        hash : T.Bytes <- Keys.keccak(Tx.octets(lower))
        Input.check(String.eq(Key.checksum(lower, Keys.hex(hash)), s), "Invalid EIP-55 checksum")
        checks(rest)

def address(value: J.Atomic) -> IO(T.Bytes):
  J.Atomic{word, xs} = value
  do IO<T.Bytes>:
    checks(xs)
    return List.drop(&2, Nat, word, 12n)

def pin(contract: String, error: String) -> IO(T.Bytes):
  do IO<T.Bytes>:
    value : J.Atomic <- Input.require(J.Atomic, J.scalar(S.Address{}, J.Str{contract}), error)
    address(value)

def checked(candidate: J.Candidate) -> IO(T.Document):
  J.Candidate{doc, xs} = candidate
  do IO<T.Document>:
    checks(xs)
    return doc

def chunk(pair: File & Result<&1, &1, U32 & String, B.Bytes>, +room: U32, chunks: List<&1, B.Bytes>,
  next: File -> U32 -> List<&1, B.Bytes> -> IO(T.Document)) -> IO(T.Document):
  match pair:
    case (file, Done{B.Bytes{0, _}}):
      do IO<T.Document>:
        File.close(file)
        b : B.Bytes = B.concat(List.reverse(&1, B.Bytes, chunks))
        c : J.Candidate <- Input.require(J.Candidate, J.parse(b), "Invalid or unsupported EIP-712 document")
        checked(c)
    case (file, Done{B.Bytes{+n, a}}):
      do IO<T.Document>:
        Input.check(U32.is_lt(n, room), "EIP-712 input exceeds 64 KiB")
        next(file, U32.sub(room, n), B.Bytes{n, a} <> chunks)
    case (file, Fail{e}):
      do IO<T.Document>:
        File.close(file)
        IO.pass(T.Document, Fail{e})

# Pipes can return short reads before EOF, including after a complete object.
def collect(fuel: Nat, file: File, +room: U32, chunks: List<&1, B.Bytes>) -> IO(T.Document):
  match fuel:
    case 0n: IO.die(T.Document, 1, "EIP-712 input exceeds 64 KiB")
    case 1n+p:
      do IO<T.Document>:
        pair : File & Result<&1, &1, U32 & String, B.Bytes> <- Files.read_bytes(file, room)
        chunk(pair, room, chunks, f => n => xs => collect(p, f, n, xs))

def read() -> IO(T.Document):
  do IO<T.Document>:
    file : File <- IO.try(File, File.open("/dev/stdin", "r"))
    collect(65537n, file, 65537, [])

def run(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      do IO<Unit>:
        doc : T.Document <- read()
        hash : T.Bytes <- P.digest_parts(~Keys.keccak, T.signing(doc))
        IO.print("0x" ++ Keys.hex(hash))
    case _: IO.die(Unit, 2, "Usage: sigmoid typed < message.json")
