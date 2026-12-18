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

def script(tap: Bool, bound: Derive.Signer) -> IO(Addr.Script):
  match tap:
    case True{}:
      do IO<Addr.Script>:
        tweaked : Derive.Signer <- IO.try(Derive.Signer, Btc.taproot.signer(bound))
        return Addr.P2TR{Derive.public(tweaked)}
    case False{}:
      IO.try(Addr.Script, Btc.p2wpkh.script(Derive.public(bound)))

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
        s : Addr.Script <- script(tap, bound)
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

def request(+mode: Policy.Mode, scope: String, +net: Addr.Network) -> IO(Unit):
  do IO<Unit>:
    +text : String <- Input.stdin()
    raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Input.base64(text), "Invalid base64 PSBT v0")
    +p : P.Psbt <- Input.require(P.Psbt, P.parse(raw), "Invalid base64 PSBT v0")
    tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(p), "Missing unsigned transaction")
    reviewed : Intent.Reviewed <- Review.review(p, tx, net, False{})
    seed : List<&2, Nat> <- Keys.seed()
    +root : Bip.Ext <- IO.try(Bip.Ext, Btc.master(net, seed))
    bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(root))
    +pub : List<&2, Nat> = Derive.public(bound)
    fp : List<&2, Nat> <- fingerprint(pub)
    jobs : List<Sign.Job> <- Sign.prepare(root, fp, p, reviewed, net)
    signing : Maybe<&2, Bip.Ext> = Keys.for_sign(Bip.Ext, mode, root)
    Approval.authorize(mode, scope, Bytes.to_hex(Tx.to_bytes(pub)), text, u => IO.bind(Bip.Ext, Unit, Keys.unlock(Bip.Ext, signing), key => Sign.send(p, jobs, key)))

# The approval scope carries the descriptor, so a code does not transfer to another signer set.
def cosign(+mode: Policy.Mode, +name: String, +net: Addr.Network, +desc: String) -> IO(Unit):
  do IO<Unit>:
    +text : String <- Input.stdin()
    raw : List<&2, Nat> <- Input.require(List<&2, Nat>, Input.base64(text), "Invalid base64 PSBT v0")
    +p : P.Psbt <- Input.require(P.Psbt, P.parse(raw), "Invalid base64 PSBT v0")
    tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(p), "Missing unsigned transaction")
    reviewed : Intent.Reviewed <- Review.review(p, tx, net, True{})
    seed : List<&2, Nat> <- Keys.seed()
    +root : Bip.Ext <- IO.try(Bip.Ext, Btc.master(net, seed))
    bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(root))
    +pub : List<&2, Nat> = Derive.public(bound)
    fp : List<&2, Nat> <- fingerprint(pub)
    account : Cosign.Account <- Cosign.enroll(desc, net, fp, root)
    jobs : List<Sign.Job> <- Cosign.prepare(root, p, reviewed, account)
    signing : Maybe<&2, Bip.Ext> = Keys.for_sign(Bip.Ext, mode, root)
    Approval.authorize(mode, "btc:" ++ name ++ ":" ++ desc, Bytes.to_hex(Tx.to_bytes(pub)), text, u => IO.bind(Bip.Ext, Unit, Keys.unlock(Bip.Ext, signing), key => Sign.send(p, jobs, key)))

def option(multisig: Bool, +cmd: String, +net: Addr.Network, name: String, value: String) -> IO(Unit):
  match multisig:
    case True{}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "review"), "Expected review --multisig DESCRIPTOR")
        cosign(Policy.Review{}, name, net, value)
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
        IO.print("Usage: sigmoid btc <xpub|address> --network <mainnet|signet|regtest> --path PATH\n       sigmoid btc review --network <mainnet|signet|regtest> < request.psbt\n       sigmoid btc sign --network <mainnet|signet|regtest> --approve CODE < request.psbt\n       sigmoid btc review --network NETWORK --multisig RECEIVE_DESCRIPTOR < request.psbt\n       sigmoid btc sign --network NETWORK --multisig RECEIVE_DESCRIPTOR --approve CODE < request.psbt\nEnter the mnemonic and optional passphrase at hidden terminal prompts.\nMainnet requires full previous transactions for every input. Check all outputs and the fee.\nA PSBT does not identify its network. Use separate keys for mainnet and test networks.")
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
        Input.check(String.eq(opt, "--path") || String.eq(opt, "--multisig"), "Expected --path or --multisig")
        net : Addr.Network <- network(flag, name)
        option(String.eq(opt, "--multisig"), cmd, net, name, value)
    case Con{cmd, Con{flag, Con{+name, Con{multi, Con{desc, Con{opt, Con{code, Nil{}}}}}}}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "sign") && String.eq(multi, "--multisig") && String.eq(opt, "--approve"), "Expected sign --multisig DESCRIPTOR --approve CODE")
        net : Addr.Network <- network(flag, name)
        cosign(Policy.Sign{code}, name, net, desc)
    case _:
      IO.die(Unit, 2, "Run sigmoid --help for usage")
