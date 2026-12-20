import Base
import ../approval.bend as Approval
import ../policy.bend as Policy
import ../input.bend as Input
import ../keys.bend as Keys
import ./path.bend as Path
import ./descriptor.bend as Descriptor
import ./review.bend as Review
import ./sign.bend as Sign
import ./cosign.bend as Cosign
import ./intent.bend as Intent
import ./spend.bend as Spend
import ../spend/attest.bend as Attest
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/derivation-program.bend as Derive
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def fingerprint(pub: List<&2, Nat>) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    hash : List<&2, Nat> <- IO.try(List<&2, Nat>, Btc.hash160.b(Tx.to_bytes(pub)))
    return List.take(&2, Nat, hash, 4n)

def show(account: Bool, tap: Bool, net: Addr.Network, path: String, root: Bip.Ext, key: Bip.Ext) -> IO(Unit):
  match account:
    case True{}:
      do IO<Unit>:
        master : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(root))
        +pub : List<&2, Nat> = Derive.public(master)
        fp : List<&2, Nat> <- fingerprint(pub)
        public : Bip.Ext <- IO.try(Bip.Ext, Btc.neuter(key))
        +xpub : String <- IO.try(String, Btc.ext.encode(public))
        +prefix : String = Descriptor.prefix(tap, Bytes.to_hex(Tx.to_bytes(fp)), path, xpub)
        IO.print(xpub)
        IO.print(Descriptor.branch(prefix, "0"))
        IO.print(Descriptor.branch(prefix, "1"))
    case False{}:
      do IO<Unit>:
        bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(key))
        s : Addr.Script <- Sign.script(tap, bound)
        a : String <- IO.try(String, Btc.address(net, s))
        IO.print(a)

def derive(+cmd: String, +net: Addr.Network, +path: String) -> IO(Unit):
  +account = String.eq(cmd, "xpub")
  do IO<Unit>:
    Input.check(Bool.or(account, String.eq(cmd, "address")), "Expected xpub or address")
    Input.bound_path(path)
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid path")
    tap : Bool <- Input.require(Bool, Path.kind(steps, account, net), "Expected a BIP84 or BIP86 path for the selected network")
    Input.check(String.eq(path, Bip.path.show(steps)), "Noncanonical path")
    seed : List<&2, Nat> <- Keys.seed()
    +root : Bip.Ext <- IO.try(Bip.Ext, Btc.master(net, seed))
    child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(steps, root))
    show(account, tap, net, path, root, child)

def output_keys(p: P.Psbt, root: Bip.Ext, fp: List<&2, Nat>, net: Addr.Network) -> IO(Spend.Keys):
  P.Psbt{_, _, maps} = p
  Sign.outputs(maps, root, fp, Path.coin_type(net))

def multi_keys(p: P.Psbt, account: Cosign.Account) -> IO(Spend.Keys):
  P.Psbt{_, _, maps} = p
  Cosign.outputs(maps, account)

def authorize(decision: Spend.Decision, prepare: Intent.Reviewed -> IO(List<Sign.Job>), +mode: Policy.Mode, scope: String, +signer: String, text: String, p: P.Psbt, root: Bip.Ext) -> IO(Unit):
  Spend.Decision{reviewed, evidence} = decision
  do IO<Unit>:
    jobs : List<Sign.Job> <- prepare(reviewed)
    signing : Maybe<&2, Bip.Ext> = Keys.for_sign(Bip.Ext, mode, root)
    Approval.authorize(mode, scope, signer, text, evidence, u => IO.bind(Bip.Ext, Unit, Keys.unlock(Bip.Ext, signing), key => Sign.send(p, jobs, key)))

def decide(+mode: Policy.Mode, scope: String, net: Addr.Network, pub: List<&2, Nat>, text: String, p: P.Psbt, details: Review.Details, keys: Spend.Keys, seed: List<&2, Nat>, root: Bip.Ext, prepare: Intent.Reviewed -> IO(List<Sign.Job>)) -> IO(Unit):
  Review.Details{reviewed, sums, wsh} = details
  +signer = Bytes.to_hex(Tx.to_bytes(pub))
  do IO<Unit>:
    own : String <- Attest.own(seed)
    decision : Spend.Decision = Spend.decide(reviewed, net, wsh, sums, keys, signer, own)
    authorize(decision, prepare, mode, scope, signer, text, p, root)


def request(mode: Policy.Mode, +scope: String, +net: Addr.Network) -> IO(Unit):
  do IO<Unit>:
    +text : String <- Input.stdin()
    raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Input.base64(text), "Invalid base64 PSBT v0")
    +p : P.Psbt <- Input.require(P.Psbt, P.parse(raw), "Invalid base64 PSBT v0")
    tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(p), "Missing unsigned transaction")
    +details : Review.Details <- Review.review(p, tx, net, False{})
    +seed : List<&2, Nat> <- Keys.seed()
    +root : Bip.Ext <- IO.try(Bip.Ext, Btc.master(net, seed))
    bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(root))
    +pub : List<&2, Nat> = Derive.public(bound)
    +fp : List<&2, Nat> <- fingerprint(pub)
    keys : Spend.Keys <- output_keys(p, root, fp, net)
    decide(mode, scope, net, pub, text, p, details, keys, seed, root, r => Sign.prepare(root, fp, p, r, net))


def enrolled(+net: Addr.Network, desc: String, +pub: List<&2, Nat>, root: Bip.Ext) -> IO(Cosign.Account):
  do IO<Cosign.Account>:
    fp : List<&2, Nat> <- fingerprint(pub)
    +account : Cosign.Account <- Cosign.enroll(desc, net, fp, root)
    mark : String <- Cosign.fingerprint(account, net)
    IO.print_err("Account fingerprint (first receive address): " ++ mark)
    return account

# Checks the account file with this signer's key and prints the fingerprint to compare with the other cosigners.
def enroll(+net: Addr.Network, file: String) -> IO(Unit):
  do IO<Unit>:
    desc : String <- Input.file(file)
    seed : List<&2, Nat> <- Keys.seed()
    +root : Bip.Ext <- IO.try(Bip.Ext, Btc.master(net, seed))
    bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(root))
    account : Cosign.Account <- enrolled(net, desc, Derive.public(bound), root)
    mark : String <- Cosign.fingerprint(account, net)
    IO.print(mark)

# The approval scope carries the descriptor, so a code does not transfer to another signer set.
def cosign(+mode: Policy.Mode, +name: String, +net: Addr.Network, file: String) -> IO(Unit):
  do IO<Unit>:
    +desc : String <- Input.file(file)
    +text : String <- Input.stdin()
    raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Input.base64(text), "Invalid base64 PSBT v0")
    +p : P.Psbt <- Input.require(P.Psbt, P.parse(raw), "Invalid base64 PSBT v0")
    tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(p), "Missing unsigned transaction")
    +details : Review.Details <- Review.review(p, tx, net, True{})
    +seed : List<&2, Nat> <- Keys.seed()
    +root : Bip.Ext <- IO.try(Bip.Ext, Btc.master(net, seed))
    bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(root))
    +pub : List<&2, Nat> = Derive.public(bound)
    +account : Cosign.Account <- enrolled(net, desc, pub, root)
    +keys : Spend.Keys <- multi_keys(p, account)
    decide(mode, "btc:" ++ name ++ ":" ++ desc, net, pub, text, p, details, keys, seed, root, r => Cosign.prepare(root, p, r, account, keys))


def account(review: Bool, +cmd: String, net: Addr.Network, name: String, file: String) -> IO(Unit):
  match review:
    case True{}:
      cosign(Policy.Review{}, name, net, file)
    case False{}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "enroll"), "Expected enroll or review with --account FILE")
        enroll(net, file)

def option(multisig: Bool, +cmd: String, +net: Addr.Network, name: String, value: String) -> IO(Unit):
  match multisig:
    case True{}:
      account(String.eq(cmd, "review"), cmd, net, name, value)
    case False{}:
      derive(cmd, net, value)

def network.name(name: String) -> IO(Addr.Network):
  match name:
    case "mainnet":
      IO.pure(Addr.Network, Addr.Main{})
    case "signet":
      IO.pure(Addr.Network, Addr.Signet{})
    case "regtest":
      IO.pure(Addr.Network, Addr.Regtest{})
    case _:
      IO.die(Addr.Network, 1, "Use mainnet, signet, or regtest")

def network(flag: String, name: String) -> IO(Addr.Network):
  do IO<Addr.Network>:
    Input.check(String.eq(flag, "--network"), "Expected --network")
    network.name(name)

def run(args: List<String>) -> IO(Unit):
  match args:
    case Con{cmd, Nil{}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "--help"), "Run sigmoid btc --help for usage")
        IO.print("Usage: sigmoid btc <xpub|address> --network <mainnet|signet|regtest> --path PATH\n       sigmoid btc review --network <mainnet|signet|regtest> < request.psbt\n       sigmoid btc sign --network <mainnet|signet|regtest> --approve CODE < request.psbt\n       sigmoid btc enroll --network NETWORK --account FILE\n       sigmoid btc review --network NETWORK --account FILE < request.psbt\n       sigmoid btc sign --network NETWORK --account FILE --approve CODE < request.psbt\nFILE holds the checksummed receive descriptor of a multisig account. Compare the printed account fingerprint with the other cosigners.\nEnter the mnemonic and optional passphrase at hidden terminal prompts.\nMainnet requires full previous transactions for every input. Check all outputs and the fee.\nA PSBT does not identify its network. Use separate keys for mainnet and test networks.")
    case Con{cmd, Con{flag, Con{+name, Nil{}}}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "review"), "Expected review, sign with --approve CODE, or a --path argument")
        net : Addr.Network <- network(flag, name)
        request(Policy.Review{}, "btc:" ++ name, net)
    case Con{"sign", Con{flag, Con{+name, Con{opt, Con{code, Nil{}}}}}}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--approve"), "Expected --approve CODE")
        net : Addr.Network <- network(flag, name)
        request(Policy.Sign{code}, "btc:" ++ name, net)
    case Con{cmd, Con{flag, Con{+name, Con{+opt, Con{value, Nil{}}}}}}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--path") || String.eq(opt, "--account"), "Expected --path or --account")
        net : Addr.Network <- network(flag, name)
        option(String.eq(opt, "--account"), cmd, net, name, value)
    case Con{cmd, Con{flag, Con{+name, Con{multi, Con{file, Con{opt, Con{code, Nil{}}}}}}}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "sign") && String.eq(multi, "--account") && String.eq(opt, "--approve"), "Expected sign --account FILE --approve CODE")
        net : Addr.Network <- network(flag, name)
        cosign(Policy.Sign{code}, name, net, file)
    case _:
      IO.die(Unit, 2, "Run sigmoid --help for usage")
