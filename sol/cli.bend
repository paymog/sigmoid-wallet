import Base
import ./wire.bend as Wire
import ../approval.bend as Approval
import ../policy.bend as Policy
import ../input.bend as Input
import ../keys.bend as Keys
import bend-kit-base58@0.1.0.1/base58.bend as B58
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-int@0.2.0.0/int.bend as Int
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

def address(pub: List<&2, Nat>) -> String:
  B58.encode.bytes(Tx.to_bytes(pub))

def contains(xs: List<&2, String>, +s: String) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{a, rest}:
      Bool.or(String.eq(a, s), contains(rest, s))

def accounts(n: Nat, +xs: List<&2, Nat>, +seen: List<&2, String>) -> IO(List<&2, String> & List<&2, Nat>):
  match n:
    case 0n:
      IO.pure(List<&2, String> & List<&2, Nat>, (seen, xs))
    case 1n+p:
      do IO<List<&2, String> & List<&2, Nat>>:
        +a : String = address(List.take(&2, Nat, xs, 32n))
        Input.check(Bool.not(contains(seen, a)), "Duplicate Solana account")
        accounts(p, List.drop(&2, Nat, xs, 32n), a <> seen)

type Transfer is Data:
  Transfer{dest: String, lamports: Int.U64}

def lamports(r: Bytes.Bytes & Maybe<&2, Int.U64>) -> IO(Int.U64):
  (_, value) = r
  Input.require(Int.U64, value, "Truncated Solana transfer amount")

def finish(v0: Bool, rest: List<&2, Nat>) -> IO(List<&2, Transfer>):
  match v0 rest:
    case True{} Con{0n, Nil{}}:
      IO.pure(List<&2, Transfer>, [])
    case False{} Nil{}:
      IO.pure(List<&2, Transfer>, [])
    case True{} _:
      IO.die(List<&2, Transfer>, 1, "Solana address lookups are not supported; expected an empty lookup list")
    case False{} _:
      IO.die(List<&2, Transfer>, 1, "Trailing Solana message bytes")

def parse.ix(n: Nat, xs: List<&2, Nat>, +keys: List<&2, String>, +writable: Nat, +v0: Bool) -> IO(List<&2, Transfer>):
  match n xs:
    case 0n rest:
      finish(v0, rest)
    case 1n+p Con{+program, Con{2n, Con{0n, Con{+dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, +tail}}}}}}}}}:
      do IO<List<&2, Transfer>>:
        Input.check(Nat.is_le(writable, program), "Solana System Program must be readonly")
        pid : String <- Input.require(String, List.get(&2, String, keys, program), "Invalid Solana program index")
        Input.check(String.eq(pid, "11111111111111111111111111111111"), "Unknown Solana program")
        Input.check(Nat.is_lt(dest, writable), "Invalid Solana transfer destination")
        a : String <- Input.require(String, List.get(&2, String, keys, dest), "Invalid Solana destination index")
        octets : List<&2, Nat> = List.take(&2, Nat, tail, 8n)
        amount : Int.U64 <- lamports(Bytes.u64(Tx.to_bytes(octets), 0, False{}))
        rest : List<&2, Transfer> <- parse.ix(p, List.drop(&2, Nat, tail, 8n), keys, writable, v0)
        return Transfer{a, amount} <> rest
    case _ _:
      IO.die(List<&2, Transfer>, 1, "Expected a native SOL System Program transfer from the fee payer")

def parse.instructions(xs: List<&2, Nat>, keys: List<&2, String>, writable: Nat, v0: Bool) -> IO(List<&2, Transfer>):
  match xs:
    case Con{+n, tail}:
      do IO<List<&2, Transfer>>:
        Input.check(Bool.and(Nat.is_lt(0n, n), Nat.is_lt(n, 128n)), "Invalid Solana instruction count")
        parse.ix(n, tail, keys, writable, v0)
    case _:
      IO.die(List<&2, Transfer>, 1, "Missing Solana instruction count")

def parse.account_tail(r: List<&2, String> & List<&2, Nat>, writable: Nat, v0: Bool) -> IO(List<&2, Transfer>):
  (reversed, body) = r
  parse.instructions(List.drop(&2, Nat, body, 32n), List.reverse(&2, String, reversed), writable, v0)

def parse.header(xs: List<&2, Nat>, +payer: String, v0: Bool) -> IO(List<&2, Transfer>):
  match xs:
    case Con{1n, Con{0n, Con{+readonly, Con{+n, +tail}}}}:
      do IO<List<&2, Transfer>>:
        # Valid transfer counts fit in one compact-u16 byte under the packet size limit.
        Input.check(Bool.and(Nat.is_lt(0n, readonly), Bool.and(Nat.is_lt(readonly, n), Nat.is_lt(n, 128n))), "Invalid Solana account header")
        Input.check(Nat.is_le(Nat.mul(32n, Nat.add(n, 1n)), List.length(&2, Nat, tail)), "Truncated Solana accounts or blockhash")
        match_pub : String = address(List.take(&2, Nat, tail, 32n))
        Input.check(String.eq(match_pub, payer), "Solana fee payer does not match the derived key")
        r : List<&2, String> & List<&2, Nat> <- accounts(Nat.sub(n, 1n), List.drop(&2, Nat, tail, 32n), [payer])
        parse.account_tail(r, Nat.sub(n, readonly), v0)
    case _:
      IO.die(List<&2, Transfer>, 1, "Expected the fee payer as the sole writable Solana signer")

def parse.message(+xs: List<&2, Nat>, payer: String) -> IO(List<&2, Transfer>):
  match xs:
    case Con{128n, tail}:
      parse.header(tail, payer, True{})
    case _:
      parse.header(xs, payer, False{})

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

def display(xs: List<&2, Transfer>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{Transfer{dest, count}, rest}:
      do IO<Unit>:
        IO.print_err(dest ++ "  " ++ Int.U64.show(count) ++ " lamports")
        display(rest)

def sign(secret: List<&2, Nat>, +message: List<&2, Nat>) -> IO(Unit):
  do IO<Unit>:
    signature : List<&2, Nat> <- Keys.edsign(secret, message)
    raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Wire.insert(signature, message), "Expected a 64-byte Solana signature")
    IO.print(Bytes.to_base64(Tx.to_bytes(raw)))

def run(mode: Maybe<&2, Policy.Mode>, path: String) -> IO(Unit):
  match mode:
    case None{}:
      do IO<Unit>:
        secret : List<&2, Nat> <- key(path)
        pub : List<&2, Nat> <- Keys.edpub(secret)
        IO.print(address(pub))
    case Some{review}:
      do IO<Unit>:
        +text : String <- Input.stdin()
        Input.check(Nat.is_le(String.length(text), 1644n), "Solana transaction exceeds 1232 bytes")
        +raw : List<&2, Nat> <- decode(Bytes.from_base64(text))
        Input.check(Nat.is_le(List.length(&2, Nat, raw), 1232n), "Solana transaction exceeds 1232 bytes")
        Input.check(String.eq(text, Bytes.to_base64(Tx.to_bytes(raw))), "Noncanonical base64 Solana transaction")
        +message : List<&2, Nat> <- unsigned(Wire.unsigned(raw))
        +secret : List<&2, Nat> <- key(path)
        pub : List<&2, Nat> <- Keys.edpub(secret)
        +payer : String = address(pub)
        transfers : List<&2, Transfer> <- parse.message(message, payer)
        display(transfers)
        Approval.authorize(review, "sol:devnet", payer, text, u => sign(secret, message))
