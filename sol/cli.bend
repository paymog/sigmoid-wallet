import Base
import ./checked.bend as Checked
import ./token.bend as T
import ./policy.bend as Spend
import ../spend/attest.bend as Attest
import ../spend/decision.bend as G
import ../spend/facts.bend as F
import ./build.bend as Build
import ./wire.bend as Wire
import ./message.bend as Message
import ../approval.bend as Approval
import ../policy.bend as Policy
import ../input.bend as Input
import ../keys.bend as Keys
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/derivation-program.bend as Derive
import ../derivation-key.bend as Key

def indices(parts: List<&2, String>) -> IO(List<&2, U32>):
  match parts:
    case Nil{}:
      IO.pure(List<&2, U32>, [])
    case Con{+part, rest}:
      do IO<List<&2, U32>>:
        +i : U32 <- Input.require(U32, U32.read(String.take(part, Nat.sub(String.length(part), 1n))), "Invalid Solana path index")
        Input.check(Bool.and(U32.is_lt(i, 2147483648), String.eq(part, U32.show(i) ++ "'")), "Expected canonical hardened Solana path index")
        tail : List<&2, U32> <- indices(rest)
        return i <> tail

def path_indices(+parts: List<&2, String>) -> IO(List<&2, U32>):
  match parts:
    case Con{"m", Con{"44'", Con{"501'", Con{_, Nil{}}}}}:
      indices(List.drop(&2, String, parts, 1n))
    case Con{"m", Con{"44'", Con{"501'", Con{_, Con{_, Nil{}}}}}}:
      indices(List.drop(&2, String, parts, 1n))
    case _:
      IO.die(List<&2, U32>, 1, "Expected m/44'/501'/account' or m/44'/501'/account'/change'")


def signer(path: String, next: Build.Bytes -> Derive.Signer -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    steps : List<&2, U32> <- path_indices(String.split(path, '/'))
    +seed : Build.Bytes <- Keys.seed()
    secret : Build.Bytes <- IO.try(Build.Bytes, Key.slip.key(~Btc.Derivation, ~Btc.derive.pure, ~Btc.derive.bind, ~Btc.derive.ask, steps, seed))
    bound : Derive.Signer <- Key.sol.signer(~IO, ~IO.pure, ~IO.bind, ~Keys.edpub, secret)
    next(seed, bound)

def display(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{line, rest}:
      do IO<Unit>:
        IO.print_err(line)
        display(rest)

def sign(key: Maybe<&2, List<&2, Nat>>, +message: List<&2, Nat>) -> IO(Unit):
  do IO<Unit>:
    secret : List<&2, Nat> <- Keys.unlock(List<&2, Nat>, key)
    signature : List<&2, Nat> <- Keys.edsign(secret, message)
    raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Wire.insert(signature, message), "Expected a 64-byte Solana signature")
    IO.print(Bytes.to_base64(Tx.to_bytes(raw)))

def approve(mode: Policy.Mode, scope: String, hash: String, text: String, secret: Maybe<&2, Build.Bytes>, preimage: Build.Bytes, +payer: String, lines: List<&2, String>, seed: Build.Bytes, facts: String -> F.Facts) -> IO(Unit):
  do IO<Unit>:
    IO.print_err("Recent blockhash: " ++ hash)
    display(lines)
    own : String <- Attest.own(seed)
    Approval.authorize(mode, scope, payer, text, Some{G.Evidence{facts(payer), own}}, u => sign(secret, preimage))

def review.request(+mode: Policy.Mode, scope: String, +hash: String, text: String, seed: Build.Bytes, secret: Build.Bytes, request: Message.Request, facts: String -> F.Facts) -> IO(Unit):
  Message.bind_hash(IO(Unit), request, hash, _ => IO.die(Unit, 1, "Recent blockhash does not match --blockhash"),
    message => payer => lines => approve(mode, scope, hash, text, Keys.for_sign(Build.Bytes, mode, secret), message, payer, lines, seed, facts))

def review.dispatch(token: Bool, mode: Policy.Mode, +scope: String, hash: String, text: String, +message: Build.Bytes, seed: Build.Bytes, bound: Derive.Signer) -> IO(Unit):
  match token bound:
    case True{} Derive.Signer{secret, pub}:
      do IO<Unit>:
        +t : T.Transfer <- Checked.candidate(message, pub)
        request : Message.Request <- Input.require(Message.Request, T.request(message, t), "Invalid SPL program, accounts or instruction")
        review.request(mode, scope ++ ":spl", hash, text, seed, secret, request, payer => Spend.spl(scope, payer, t))
    case False{} Derive.Signer{secret, +pub}:
      do IO<Unit>:
        +rows : List<&2, Message.Transfer> <- Input.accepted(List<&2, Message.Transfer>, Message.parse(message, pub))
        request : Message.Request <- Input.accepted(Message.Request, Message.request(message, pub, rows))
        review.request(mode, scope, hash, text, seed, secret, request, payer => Spend.native(scope, payer, rows))

def run(mode: Maybe<&2, Policy.Mode>, mainnet: Bool, +hash: String, path: String) -> IO(Unit):
  match mode:
    case None{}:
      signer(path, _ => bound => IO.print(Message.address(Derive.public(bound))))
    case Some{review}:
      do IO<Unit>:
        Input.check(Nat.is_le(32n, String.length(hash)) && Nat.is_le(String.length(hash), 44n), "Supply --blockhash HASH from the selected Solana cluster")
        +text : String <- Input.stdin()
        Input.check(Nat.is_le(String.length(text), 1644n), "Solana transaction exceeds 1232 bytes")
        +token : Bool = String.starts_with(text, "spl:")
        +raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Input.base64(String.drop(text, Bool.pick(Nat, token, 4n, 0n))), "Invalid base64 Solana transaction")
        Input.check(Nat.is_le(List.length(&2, Nat, raw), 1232n), "Solana transaction exceeds 1232 bytes")
        message : List<&2, Nat> <- Input.accepted(List<&2, Nat>, Wire.unsigned(raw))
        signer(path, seed => bound => review.dispatch(token, review, Build.scope(mainnet), hash, text, message, seed, bound))
