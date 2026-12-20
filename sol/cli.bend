import Base
import ./checked.bend as Checked
import ./token.bend as T
import ./policy.bend as Spend
import ../spend/attest.bend as Attest
import ../spend/decision.bend as G
import ../spend/facts.bend as F
import ../spend/state.bend as State
import ../spend/rules.bend as Rules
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
    Approval.authorize(mode, scope, payer, text, Some{G.Evidence{facts(payer), own, []}}, u => sign(secret, preimage))

def review.request(+mode: Policy.Mode, scope: String, +hash: String, text: String, seed: Build.Bytes, secret: Build.Bytes, request: Message.Request, facts: String -> F.Facts) -> IO(Unit):
  Message.bind_hash(IO(Unit), request, hash, _ => IO.die(Unit, 1, "Recent blockhash does not match --blockhash"),
    message => payer => lines => approve(mode, scope, hash, text, Keys.for_sign(Build.Bytes, mode, secret), message, payer, lines, seed, facts))

def extra(network: String, +payer: Build.Bytes, +create: Bool, budget: Spend.Budget) -> IO(Word(256n)):
  do IO<Word(256n)>:
    rules : Maybe<&2, Rules.Rules> <- State.load(Message.address(payer), Some{network})
    _: Rules.Rules <- Input.require(Rules.Rules, rules, "Extra Solana instructions require a spending policy")
    +tip : Word(256n) <- Input.require(Word(256n), Spend.surcharge(budget), "Solana priority fee overflow")
    +rent : Word(256n) = Spend.rent(create)
    +cost : Word(256n) <- Input.require(Word(256n), F.add(Spend.fee(), F.add(rent, Some{tip})), "Solana fee overflow")
    IO.print_err("Priority fee: " ++ F.decimal(tip) ++ " lamports")
    IO.print_err("Account rent bound: " ++ F.decimal(rent) ++ " lamports")
    IO.print_err("Total fee bound: " ++ F.decimal(cost) ++ " lamports")
    return cost

def review.native(layout: Maybe<&2, Spend.Native>, mode: Policy.Mode, +scope: String, hash: String, text: String, +message: Build.Bytes, seed: Build.Bytes, secret: Build.Bytes, +pub: Build.Bytes) -> IO(Unit):
  match layout:
    case None{}:
      do IO<Unit>:
        +rows : List<&2, Message.Transfer> <- Input.accepted(List<&2, Message.Transfer>, Message.parse(message, pub))
        request : Message.Request <- Input.accepted(Message.Request, Message.request(message, pub, rows))
        review.request(mode, scope, hash, text, seed, secret, request, payer => Spend.native(scope, payer, rows, Spend.fee()))
    case Some{+x}:
      Spend.Layout{_, _, _, _, _, budget, _, _} = x
      do IO<Unit>:
        Input.check(Message.same(message, Spend.extended(x)), "Invalid Solana compute budget")
        +rows : List<&2, Message.Transfer> <- Input.accepted(List<&2, Message.Transfer>, Message.parse(Spend.plain(x), pub))
        request : Message.Request <- Input.accepted(Message.Request, Message.request(message, pub, rows))
        cost : Word(256n) <- extra(scope, pub, False{}, budget)
        review.request(mode, scope, hash, text, seed, secret, request, payer => Spend.native(scope, payer, rows, cost))

def review.token(extended: Bool, mode: Policy.Mode, +scope: String, hash: String, text: String, +message: Build.Bytes, seed: Build.Bytes, secret: Build.Bytes, +pub: Build.Bytes) -> IO(Unit):
  match extended:
    case False{}:
      do IO<Unit>:
        +t : T.Transfer <- Checked.candidate(message, pub)
        request : Message.Request <- Input.require(Message.Request, T.request(message, t), "Invalid SPL program, accounts or instruction")
        review.request(mode, scope ++ ":spl", hash, text, seed, secret, request, payer => Spend.spl(scope, payer, t, Spend.fee()))
    case True{}:
      do IO<Unit>:
        +n : Nat <- Input.require(Nat, List.get(&2, Nat, message, 3n), "Missing SPL accounts")
        Input.check(Nat.is_le(7n, n) && Nat.is_le(n, 9n), "Expected a single SPL TransferChecked")
        +block : Nat = Nat.add(4n, Nat.mul(n, 32n))
        +end : Nat = List.length(&2, Nat, message)
        decimals : Nat <- Input.require(Nat, List.get(&2, Nat, message, Nat.sub(end, 1n)), "Missing decimals")
        units : Build.Bytes = List.take(&2, Nat, List.drop(&2, Nat, message, Nat.sub(end, 9n)), 8n)
        +t : T.Transfer <- Checked.transfer(pub, T.key(message, 100n), T.key(message, 132n), T.key(message, block), units, decimals)
        +b : Spend.Budget = Spend.budget(List.drop(&2, Nat, message, 33n+block))
        +c : Spend.Creation = Spend.token_creation(n, end, Spend.count(b))
        Input.check(Message.same(message, Spend.token_message(t, c, b)), "Invalid SPL program, accounts or instruction")
        cost : Word(256n) <- extra(scope, pub, Spend.creates(c), b)
        request : Message.Request = Message.Request{message, Message.address(pub), T.lines(t)}
        review.request(mode, scope ++ ":spl", hash, text, seed, secret, request, payer => Spend.spl(scope, payer, t, cost))

def review.dispatch(token: Bool, mode: Policy.Mode, scope: String, hash: String, text: String, +message: Build.Bytes, seed: Build.Bytes, bound: Derive.Signer) -> IO(Unit):
  match token bound:
    case True{} Derive.Signer{secret, pub}:
      review.token(Nat.is_lt(246n, List.length(&2, Nat, message)), mode, scope, hash, text, message, seed, secret, pub)
    case False{} Derive.Signer{secret, pub}:
      review.native(Spend.layout(message), mode, scope, hash, text, message, seed, secret, pub)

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
