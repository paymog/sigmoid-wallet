import Base
import ../input.bend as Input
import ./english.bend as English
import bend-kit-bitcoin@0.1.8.0/bip39.bend as Words
import ./path.bend as Path
import ./review.bend as Review
import ./sign.bend as Sign
import bend-kit-bitcoin@0.1.8.0/bitcoin.bend as Btc
import bend-kit-bitcoin@0.1.8.0/address.bend as Addr
import bend-kit-bitcoin@0.1.8.0/bip32.bend as Bip
import bend-kit-bitcoin@0.1.8.0/psbt.bend as P
import bend-kit-bitcoin@0.1.8.0/tx.bend as Tx
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def master(pair: String & String, net: Addr.Network) -> IO(Bip.Ext):
  (+phrase, pass) = pair
  do IO<Bip.Ext>:
    +words : List<&2, String> = Words.split(phrase)
    Input.check(String.eq(Words.phrase(words), phrase), "Invalid mnemonic spacing")
    indices : Maybe<&2, List<&2, Nat>> = Words.indices(Words.split(English.text()), words)
    checked : Maybe<&2, List<&2, Nat>> <- Btc.mnemonic.verify(Btc.mnemonic.split(indices))
    entropy : List<&2, Nat> <- Input.require(List<&2, Nat>, checked, "Invalid English BIP39 mnemonic")
    seed : Bytes.Bytes <- IO.try(Bytes.Bytes, Btc.mnemonic.seed(phrase, pass))
    IO.try(Bip.Ext, Btc.master(net, Tx.of_bytes(seed)))

def pubkey(key: Bip.Ext) -> IO(List<&2, Nat>):
  match key:
    case Bip.Ext{_, _, _, _, _, Bip.Public{pub}}:
      IO.pure(List<&2, Nat>, pub)
    case _:
      IO.die(List<&2, Nat>, 1, "Expected a public key")

def fingerprint(root: Bip.Ext) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    e : Bip.Ext <- IO.try(Bip.Ext, Btc.neuter(root))
    pub : List<&2, Nat> <- pubkey(e)
    hash : List<&2, Nat> <- IO.try(List<&2, Nat>, Btc.hash160.b(Tx.to_bytes(pub)))
    return List.take(&2, Nat, hash, 4n)

def script(tap: Bool, pub: List<&2, Nat>) -> IO(Addr.Script):
  match tap:
    case True{}:
      IO.try(Addr.Script, Btc.p2tr.script(List.drop(&2, Nat, pub, 1n), None{}))
    case False{}:
      IO.try(Addr.Script, Btc.p2wpkh.script(pub))

def show(account: Bool, tap: Bool, net: Addr.Network, path: String, root: Bip.Ext, key: Bip.Ext) -> IO(Unit):
  match account:
    case True{}:
      do IO<Unit>:
        fp : List<&2, Nat> <- fingerprint(root)
        +xpub : String <- IO.try(String, Btc.ext.encode(key))
        prefix : String = Bool.pick(String, tap, "tr(", "wpkh(")
        IO.print(xpub)
        IO.print(prefix ++ "[" ++ Bytes.to_hex(Tx.to_bytes(fp)) ++ String.drop(path, 1n) ++ "]" ++ xpub ++ "/0/*)")
    case False{}:
      do IO<Unit>:
        pub : List<&2, Nat> <- pubkey(key)
        s : Addr.Script <- script(tap, pub)
        a : String <- IO.try(String, Btc.address(net, s))
        IO.print(a)

def bounded(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}:
      True{}
    case Con{part, rest}:
      Bool.and(Nat.is_le(String.length(part), 11n), bounded(rest))

def derive(+cmd: String, +net: Addr.Network, +path: String) -> IO(Unit):
  +account = String.eq(cmd, "xpub")
  do IO<Unit>:
    Input.check(Bool.or(account, String.eq(cmd, "address")), "Expected xpub or address")
    Input.check(Nat.is_le(String.length(path), 40n), "Path too long")
    Input.check(bounded(String.split(path, '/')), "Path index too long")
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid path")
    tap : Bool <- Input.require(Bool, Path.kind(steps, account), "Expected a BIP84 or BIP86 test network path")
    Input.check(String.eq(path, Bip.path.show(steps)), "Noncanonical path")
    pair : String & String <- Input.secrets()
    +root : Bip.Ext <- master(pair, net)
    child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(steps, root))
    key : Bip.Ext <- IO.try(Bip.Ext, Btc.neuter(child))
    show(account, tap, net, path, root, key)

def sign(+net: Addr.Network) -> IO(Unit):
  do IO<Unit>:
    text : String <- Input.stdin()
    +p : P.Psbt <- Input.require(P.Psbt, P.parse.base64(text), "Invalid base64 PSBT v0")
    +tx : Tx.Tx <- Input.require(Tx.Tx, P.tx(p), "Missing unsigned transaction")
    prevs : List<&2, Tx.TxOut> <- Review.review(p, tx, net)
    pair : String & String <- Input.secrets()
    +root : Bip.Ext <- master(pair, net)
    fp : List<&2, Nat> <- fingerprint(root)
    result : Maybe<&2, P.Psbt> <- Sign.sign(root, fp, p, tx, prevs)
    signed : P.Psbt <- Input.require(P.Psbt, result, "No matching input or unsafe signing request")
    IO.print(P.serialize.base64(signed))

def network(flag: String, +name: String) -> IO(Addr.Network):
  do IO<Addr.Network>:
    Input.check(String.eq(flag, "--network"), "Expected --network")
    Input.check(Bool.or(String.eq(name, "signet"), String.eq(name, "regtest")), "Use signet or regtest")
    return Bool.pick(Addr.Network, String.eq(name, "signet"), Addr.Signet{}, Addr.Regtest{})

def run(args: List<String>) -> IO(Unit):
  match args:
    case Con{cmd, Nil{}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "--help"), "Run sigmoid btc --help for usage")
        IO.print("Usage: sigmoid btc <xpub|address> --network <signet|regtest> --path PATH\n       sigmoid btc sign --network <signet|regtest> < request.psbt\nSet SIGMOID_MNEMONIC and optionally SIGMOID_PASSPHRASE. Test keys only.")
    case Con{cmd, Con{flag, Con{name, Nil{}}}}:
      do IO<Unit>:
        Input.check(String.eq(cmd, "sign"), "Expected sign or a --path argument")
        net : Addr.Network <- network(flag, name)
        sign(net)
    case Con{cmd, Con{flag, Con{name, Con{opt, Con{path, Nil{}}}}}}:
      do IO<Unit>:
        Input.check(String.eq(opt, "--path"), "Expected --path")
        net : Addr.Network <- network(flag, name)
        derive(cmd, net, path)
    case _:
      IO.die(Unit, 2, "Run sigmoid --help for usage")
