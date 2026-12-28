import Base
import ./shape.bend as H
import ./ata.bend as Ata
import ./policy.bend as Spend
import ../spend/attest.bend as Attest
import ../spend/decision.bend as G
import ../spend/facts.bend as F
import ./build.bend as Build
import ./wire.bend as Wire
import ./message.bend as Message
import ./address.bend as Address
import ./durable.bend as D
import ./token.bend as T
import ../amount-word.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int
import ../approval.bend as Approval
import ../policy.bend as Policy
import ../input.bend as Input
import ../keys.bend as Keys
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/derivation-program.bend as Derive
import ../derivation-key.bend as Key

type Trust is Data:
  Recent{hash: String}
  Durable{account: String, value: String}

def signer(path: String, next: Build.Bytes -> Derive.Signer -> IO(Unit)) -> IO(Unit):
  do IO<Unit>:
    steps : List<&2, U32> <- Input.accepted(List<&2, U32>, Spend.path_indices(String.split(path, '/')))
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

def accounts(token: Bool, +durable: Bool, +msg: Build.Bytes, payer: Build.Bytes) -> IO(Spend.Accounts):
  match token:
    case False{}: IO.pure(Spend.Accounts, Spend.Sol{})
    case True{}:
      do IO<Spend.Accounts>:
        +mint : Build.Bytes = Bool.pick(Build.Bytes, durable, D.mint(msg), H.mint(msg))
        owner : Build.Bytes = Bool.pick(Build.Bytes, durable, D.owner(msg), H.owner(msg))
        source : Build.Bytes <- Ata.account(payer, mint)
        dest : Build.Bytes <- Ata.account(owner, mint)
        return Spend.Spl{source, dest}

def extra(x: Spend.Extra, cost: Word(256n)) -> IO(Unit):
  match x:
    case Spend.Plain{}: IO.pure(Unit, Unit{})
    case Spend.Policy{tip, rent}:
      do IO<Unit>:
        IO.print_err("Priority fee: " ++ F.decimal(tip) ++ " lamports")
        IO.print_err("Account rent bound: " ++ F.decimal(rent) ++ " lamports")
        IO.print_err("Total fee bound: " ++ F.decimal(cost) ++ " lamports")

def total(xs: List<&2, F.Payment>) -> IO(Unit):
  match xs:
    case +a <> +b <> rest:
      do IO<Unit>:
        sum : Word(256n) <- Input.require(Word(256n), F.total(a <> b <> rest), "SOL total overflow")
        IO.print_err("Total: " ++ F.decimal(sum) ++ " lamports")
    case _: IO.pure(Unit, Unit{})

def approve(mode: Policy.Mode, scope: String, text: String, secret: Maybe<&2, Build.Bytes>, preimage: Build.Bytes, payer: String, lines: List<&2, String>, seed: Build.Bytes, +facts: F.Facts) -> IO(Unit):
  F.Facts{_, _, _, _, xs, _} = facts
  do IO<Unit>:
    display(lines)
    total(xs)
    own : String <- Attest.own(seed)
    Approval.authorize(mode, scope, payer, text, Some{G.Evidence{facts, own, []}}, u => sign(secret, preimage))

def review.request(+mode: Policy.Mode, scope: String, text: String, seed: Build.Bytes, secret: Build.Bytes, preimage: Build.Bytes, lines: List<&2, String>, +facts: F.Facts) -> IO(Unit):
  F.Facts{_, payer, _, _, _, _} = facts
  approve(mode, scope, text, Keys.for_sign(Build.Bytes, mode, secret), preimage, payer, lines, seed, facts)

def trusted(+text: String) -> IO(Build.Bytes):
  do IO<Build.Bytes>:
    Input.check(Spend.hash_size(text), "Expected a base58 nonce account and value")
    +key : Build.Bytes <- Input.require(Build.Bytes, Address.decode(text), "Invalid base58 nonce account or value")
    Input.check(Nat.is_eq(List.length(&2, Nat, key), 32n) && String.eq(Message.address(key), text), "Invalid nonce account or value")
    return key

def limit(units: Word(32n)) -> String:
  "Compute unit limit: " ++ Int.U64.show(Int.U64{Amount.join(32n, 32n, units, Word.zero(32n))})

def budget(b: H.Budget, lines: List<&2, String>) -> List<&2, String>:
  match b:
    case H.Default{}: lines
    case H.Limit{units}: limit(units) <> lines
    case H.Priced{units, price}: limit(units) <> ("Micro-lamports per unit: " ++ Int.U64.show(Int.U64{price})) <> lines

def creation(c: H.Creation) -> String:
  match c:
    case H.Existing{}: "Use the existing token account."
    case H.Create{}: "Create the recipient token account."
    case H.Idempotent{}: "Create the recipient token account if missing."

def payment(p: D.Payment, payer: Build.Bytes, value: Build.Bytes) -> List<&2, String>:
  match p:
    case D.Sol{to, units}: [Message.line(Message.address(to), units)]
    case D.Spl{src, dst, mint, owner, units, decimals, c}:
      creation(c) <> T.lines(T.Checked{payer, src, dst, mint, owner, value, units, decimals})

def durable(a: D.Approved) -> List<&2, String>:
  D.Approved{+payer, account, +value, p, b, fee, _} = a
  ("Nonce account: " ++ Message.address(account)) <> ("Nonce value: " ++ Message.address(value)) <>
    ("Nonce authority (payer): " ++ Message.address(payer)) <>
    "Approval does not expire while this nonce value is unused." <>
    "A failed transaction can still consume the nonce and charge the fee." <>
    ("Total fee bound: " ++ F.decimal(fee) ++ " lamports") <> budget(b, payment(p, payer, value))

def recent(mode: Policy.Mode, scope: String, +hash: String, text: String, seed: Build.Bytes, secret: Build.Bytes, msg: Build.Bytes, accepted: Spend.Accepted) -> IO(Unit):
  Spend.Accepted{_, +facts, review, x} = accepted
  F.Facts{_, payer, _, _, _, cost} = facts
  do IO<Unit>:
    extra(x, cost)
    Message.bind_hash(IO(Unit), Message.Request{msg, payer, Spend.lines(review)}, hash, _ => IO.die(Unit, 1, "Recent blockhash does not match --blockhash"),
      message => _ => ls => review.request(mode, scope, text, seed, secret, message, ("Recent blockhash: " ++ hash) <> ls, facts))

def review.dispatch(trust: Trust, +mode: Policy.Mode, +main: Bool, +token: Bool, text: String, seed: Build.Bytes, secret: Build.Bytes, +msg: Build.Bytes, +pub: Build.Bytes) -> IO(Unit):
  match trust:
    case Recent{+hash}:
      do IO<Unit>:
        keys : Spend.Accounts <- accounts(token, False{}, msg, pub)
        accepted : Spend.Accepted <- Input.accepted(Spend.Accepted, D.recent(keys, Build.scope(main), msg, pub))
        recent(mode, D.scope(False{}, main, token), hash, text, seed, secret, msg, accepted)
    case Durable{address, nonce}:
      do IO<Unit>:
        account : Build.Bytes <- trusted(address)
        value : Build.Bytes <- trusted(nonce)
        keys : Spend.Accounts <- accounts(token, True{}, msg, pub)
        +a : D.Approved <- Input.accepted(D.Approved, D.decide(keys, Build.scope(main), pub, account, value, msg))
        review.request(mode, D.scope(True{}, main, token), text, seed, secret, D.preimage(a), durable(a), D.facts(Build.scope(main), a))

def payload(trust: Trust, +text: String) -> IO(Spend.Input):
  match trust:
    case Recent{hash}:
      do IO<Spend.Input>:
        Input.check(Spend.hash_size(hash), "Supply --blockhash HASH from the selected Solana cluster")
        Input.accepted(Spend.Input, Spend.packet(text))
    case Durable{_, _}:
      do IO<Spend.Input>:
        Input.check(String.starts_with(text, "nonce:"), "Expected nonce: or nonce:spl: with --nonce")
        Input.accepted(Spend.Input, Spend.packet(String.drop(text, 6n)))

def inspect(packet: Spend.Input, bound: Derive.Signer, trust: Trust, mode: Policy.Mode, mainnet: Bool, text: String, seed: Build.Bytes) -> IO(Unit):
  Spend.Packet{token, msg} = packet
  Derive.Signer{secret, pub} = bound
  review.dispatch(trust, mode, mainnet, token, text, seed, secret, msg, pub)

def run(mode: Maybe<&2, Policy.Mode>, mainnet: Bool, +trust: Trust, path: String) -> IO(Unit):
  match mode:
    case None{}:
      signer(path, _ => bound => IO.print(Message.address(Derive.public(bound))))
    case Some{review}:
      do IO<Unit>:
        +text : String <- Input.stdin()
        packet : Spend.Input <- payload(trust, text)
        signer(path, seed => bound => inspect(packet, bound, trust, review, mainnet, text, seed))
