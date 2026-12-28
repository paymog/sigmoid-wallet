import Base
import ./account.bend as Account
import ./intent.bend as I
import ./typed.bend as T
import ./typed-cli.bend as Typed
import ./typed-json.bend as J
import ./typed-schema.bend as S
import ./vote.bend as V
import ../approval.bend as Approval
import ../bitcoin/tx.bend as Tx
import ../derivation-key.bend as Key
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ../preimage.bend as P
import ../wallet/recover-words.bend as Recover
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def recovered(pair: U32 & Array<U32>) -> IO(T.Bytes):
  (n, a) = pair
  do IO<T.Bytes>:
    h : T.Bytes <- Keys.keccak(Tx.of_bytes(Bytes.Bytes{n, a}))
    return List.drop(&2, Nat, h, 12n)

def recover(data: Bytes.Bytes) -> IO(T.Bytes):
  Bytes.Bytes{n, a} = data
  do IO<T.Bytes>:
    pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Recover.recover.words(n, a))
    recovered(pair)

def verify(hash: T.Bytes, +sig: T.Bytes, signer: T.Bytes) -> IO(Unit):
  do IO<Unit>:
    half : T.Bytes <- Keys.unhex("7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0")
    Input.check(I.ordered(List.take(&2, Nat, List.drop(&2, Nat, sig, 32n), 32n), half), "Noncanonical signature")
    actual : T.Bytes <- recover(Tx.to_bytes(List.append(&2, Nat, hash, sig)))
    Input.check(I.equal_bytes(signer, actual), "Wrong vote signer")
    parity : Nat <- Input.require(Nat, List.get(&2, Nat, sig, 64n), "Missing signature parity")
    IO.print("0x" ++ Keys.hex(List.append(&2, Nat, List.take(&2, Nat, sig, 64n), [27n+parity])))

def sign(key: Maybe<&2, T.Bytes>, signer: T.Bytes, doc: T.Document) -> IO(Unit):
  do IO<Unit>:
    secret : T.Bytes <- Keys.unlock(T.Bytes, key)
    +hash : T.Bytes <- P.digest_parts(~Keys.keccak, T.signing(doc))
    sig : T.Bytes <- Keys.recoverable(secret, hash)
    verify(hash, sig, signer)

def prepare(+net: I.Network, +g: T.Bytes, +doc: T.Document, +mode: Policy.Mode, bound: Key.EvmSigner) -> IO(Unit):
  Key.EvmSigner{key, +address} = bound
  do IO<Unit>:
    +s : T.Bytes <- Keys.unhex(String.drop(address, 2n))
    vote : V.Vote <- Input.require(V.Vote, V.decide(doc, net, g, s), "Only Governor v4 or v5 Ballot votes are allowed. Check the network, governor, voter, support (0-2) and printable app name and version (up to 64 ASCII characters each).")
    +text : String = String.join(V.lines(net, g, s, vote), "\n")
    IO.print_err(text)
    locked : Maybe<&2, T.Bytes> = Keys.for_sign(T.Bytes, mode, key)
    Approval.authorize(mode, V.scope(net), address, text, None{}, _ => sign(locked, s, doc))

def governor(a: J.Atomic) -> IO(T.Bytes):
  J.Atomic{word, checks} = a
  do IO<T.Bytes>:
    Typed.checks(checks)
    return List.drop(&2, Nat, word, 12n)

def usage() -> String:
  "sigmoid vote review|sign --network PROFILE --governor ADDRESS [--path PATH] [--approve CODE] < ballot.json"

def action(cmd: String, rest: List<String>) -> IO(Policy.Mode):
  match rest:
    case Nil{}:
      do IO<Policy.Mode>:
        Input.check(String.eq(cmd, "review"), "Review first. Sign requires --approve CODE.")
        return Policy.Review{}
    case opt <> code <> Nil{}:
      do IO<Policy.Mode>:
        Input.check(String.eq(cmd, "sign") && String.eq(opt, "--approve"), usage())
        return Policy.Sign{code}
    case _: IO.die(Policy.Mode, 2, usage())

def execute(cmd: String, profile: String, contract: String, +path: String, rest: List<String>) -> IO(Unit):
  do IO<Unit>:
    mode : Policy.Mode <- action(cmd, rest)
    Input.bound_path(path)
    net : I.Network <- Input.require(I.Network, I.lookup(profile), "Expected eth:mainnet, eth:sepolia, base:mainnet, base:sepolia, hype:mainnet or hype:testnet")
    pin : J.Atomic <- Input.require(J.Atomic, J.scalar(S.Address{}, J.Str{contract}), "Invalid governor address")
    g : T.Bytes <- governor(pin)
    doc : T.Document <- Typed.read()
    Account.key(path, key => _ => IO.bind(Key.EvmSigner, Unit, Account.signer(key), prepare(net, g, doc, mode)))

def options(+cmd: String, +profile: String, +contract: String, args: List<String>) -> IO(Unit):
  match args:
    case +opt <> +value <> rest:
      Bool.pick(List<String> -> IO(Unit), String.eq(opt, "--path"),
        xs => execute(cmd, profile, contract, value, xs),
        xs => execute(cmd, profile, contract, "m/44'/60'/0'/0/0", opt <> value <> xs))(rest)
    case _: execute(cmd, profile, contract, "m/44'/60'/0'/0/0", args)

def run(args: List<String>) -> IO(Unit):
  match args:
    case flag <> Nil{}:
      do IO<Unit>:
        Input.check(String.eq(flag, "--help"), usage())
        IO.print(usage() ++ "\nProfiles: eth:mainnet, eth:sepolia, base:mainnet, base:sepolia, hype:mainnet, hype:testnet. Verify the profile and governor independently.")
    case cmd <> network <> profile <> governor_flag <> contract <> rest:
      do IO<Unit>:
        Input.check(String.eq(network, "--network") && String.eq(governor_flag, "--governor"), usage())
        options(cmd, profile, contract, rest)
    case _: IO.die(Unit, 2, usage())
