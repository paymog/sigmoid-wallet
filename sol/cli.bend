import Base
import ./wire.bend as Wire
import ./message.bend as Message
import ../approval.bend as Approval
import ../policy.bend as Policy
import ../input.bend as Input
import ../source.bend as Source
import ../keys.bend as Keys
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import ../bitcoin/bitcoin.bend as Btc

def indices(parts: List<&2, String>) -> IO(List<&2, U32>):
  match parts:
    case Nil{}:
      IO.pure(List<&2, U32>, [])
    case Con{+part, rest}:
      do IO<List<&2, U32>>:
        +i : U32 <- Input.require(U32, U32.read(String.take(part, Nat.sub(String.length(part), 1n))), "Invalid Solana path index")
        Input.check(Bool.and(U32.is_lt(i, 2147483648), String.eq(part, U32.show(i) ++ "'")), "Expected canonical hardened Solana path index")
        tail : List<&2, U32> <- indices(rest)
        return U32.or(i, 2147483648) <> tail

def path_indices(+parts: List<&2, String>) -> IO(List<&2, U32>):
  match parts:
    case Con{"m", Con{"44'", Con{"501'", Con{_, Nil{}}}}}:
      indices(List.drop(&2, String, parts, 1n))
    case Con{"m", Con{"44'", Con{"501'", Con{_, Con{_, Nil{}}}}}}:
      indices(List.drop(&2, String, parts, 1n))
    case _:
      IO.die(List<&2, U32>, 1, "Expected m/44'/501'/account' or m/44'/501'/account'/change'")

def mac(key: Bytes.Bytes, msg: Bytes.Bytes) -> IO(List<&2, Nat>):
  Bytes.Bytes{kn, kb} = key
  Bytes.Bytes{mn, mb} = msg
  do IO<List<&2, Nat>>:
    r : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Crypto.hmac.words("SHA512", kn, kb, mn, mb)
    IO.pass(List<&2, Nat>, Btc.digest.octets(r))

def be32(+i: U32) -> List<&2, Nat>:
  [U32.to_nat(U32.shrn(i, 24n)), U32.to_nat(U32.and(U32.shrn(i, 16n), 255)), U32.to_nat(U32.and(U32.shrn(i, 8n), 255)), U32.to_nat(U32.and(i, 255))]

def derive(steps: List<&2, U32>, +node: List<&2, Nat>) -> IO(List<&2, Nat>):
  match steps:
    case Nil{}:
      IO.pure(List<&2, Nat>, List.take(&2, Nat, node, 32n))
    case Con{i, rest}:
      do IO<List<&2, Nat>>:
        code : List<&2, Nat> = List.drop(&2, Nat, node, 32n)
        msg : List<&2, Nat> = 0n <> Tx.cat(List.take(&2, Nat, node, 32n), be32(i))
        child : List<&2, Nat> <- mac(Tx.to_bytes(code), Tx.to_bytes(msg))
        derive(rest, child)

def key(path: String) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    steps : List<&2, U32> <- path_indices(String.split(path, '/'))
    seed : List<&2, Nat> <- Keys.seed()
    node : List<&2, Nat> <- mac(Bytes.from_string("ed25519 seed"), Tx.to_bytes(seed))
    derive(steps, node)

def prepared(result: Result<&2, &2, String, Message.Request>) -> IO(Message.Request):
  match result:
    case Done{request}:
      IO.pure(Message.Request, request)
    case Fail{error}:
      IO.die(Message.Request, 1, error)

def unsigned(result: Result<&2, &2, String, List<&2, Nat>>) -> IO(List<&2, Nat>):
  match result:
    case Done{message}:
      IO.pure(List<&2, Nat>, message)
    case Fail{error}:
      IO.die(List<&2, Nat>, 1, error)

def decode(b: Maybe<&1, Bytes.Bytes>) -> IO(List<&2, Nat>):
  match b:
    case Some{data}:
      IO.pure(List<&2, Nat>, Tx.of_bytes(data))
    case None{}:
      IO.die(List<&2, Nat>, 1, "Invalid base64 Solana transaction")

def display(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{line, rest}:
      do IO<Unit>:
        IO.print_err(line)
        display(rest)

def sign(secret: List<&2, Nat>, +message: List<&2, Nat>) -> IO(Unit):
  do IO<Unit>:
    signature : List<&2, Nat> <- Keys.edsign(secret, message)
    raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Wire.insert(signature, message), "Expected a 64-byte Solana signature")
    IO.print(Bytes.to_base64(Tx.to_bytes(raw)))

def review.request(mode: Policy.Mode, text: String, secret: List<&2, Nat>, request: Message.Request) -> IO(Unit):
  Message.Request{preimage, payer, lines} = request
  do IO<Unit>:
    display(lines)
    Approval.authorize(mode, "sol:devnet", payer, text, u => sign(secret, preimage))

def run(mode: Maybe<&2, Policy.Mode>, path: String) -> IO(Unit):
  match mode:
    case None{}:
      do IO<Unit>:
        secret : List<&2, Nat> <- key(path)
        pub : List<&2, Nat> <- Keys.edpub(secret)
        IO.print(Message.address(pub))
    case Some{review}:
      do IO<Unit>:
        +text : String <- Source.stdin()
        Input.check(Nat.is_le(String.length(text), 1644n), "Solana transaction exceeds 1232 bytes")
        +raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Input.base64(text), "Invalid base64 Solana transaction")
        Input.check(Nat.is_le(List.length(&2, Nat, raw), 1232n), "Solana transaction exceeds 1232 bytes")
        Input.check(String.eq(text, Bytes.to_base64(Tx.to_bytes(raw))), "Noncanonical base64 Solana transaction")
        message : List<&2, Nat> <- unsigned(Wire.unsigned(raw))
        +secret : List<&2, Nat> <- key(path)
        pub : List<&2, Nat> <- Keys.edpub(secret)
        request : Message.Request <- prepared(Message.prepare(message, pub))
        review.request(review, text, secret, request)
