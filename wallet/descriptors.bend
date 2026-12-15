import Base
import ./core.bend as Core
import ./profile.bend as Profile
import ./store.bend as Store
import ./account.bend as Account
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../btc/descriptor.bend as Descriptor
import ../btc/path.bend as Path
import ../input.bend as Input
import ../decoding.bend as Decode
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def key_ok(key: Maybe<&2, Bip.Ext>, steps: List<&2, Bip.Step>, net: Addr.Network) -> Bool:
  match key steps:
    case Some{Bip.Ext{version, 3n, _, child, _, Bip.Public{_}}} Con{_, Con{_, Con{Bip.Step{account, True{}}, Nil{}}}}:
      Nat.is_eq(version, Bip.pub.version(net)) && Nat.is_eq(child, Bip.child.number(True{}, account))
    case _ _:
      False{}

def public_key(m: Maybe<&2, Addr.Check>, steps: List<&2, Bip.Step>, net: Addr.Network) -> Bool:
  match m:
    case Some{Addr.Check{payload, _}}:
      key_ok(Bip.ext.read(payload), steps, net)
    case None{}:
      False{}

def address(v: Json.Val) -> IO(String):
  match v:
    case Json.Arr{[Json.Str{b}]}:
      IO.pure(String, Bytes.to_string(b))
    case _:
      IO.die(String, 1, "Expected a single derived address")

def derive(node: Core.Node, desc: String, +index: Nat) -> IO(String):
  do IO<String>:
    reply : Core.Reply <- Core.call(node, "deriveaddresses", [Json.Str{Json.utf8(desc)}, Json.Arr{[Json.Num{Bytes.from_string(Nat.show(index))}, Json.Num{Bytes.from_string(Nat.show(index))}]}])
    result : Json.Val <- Core.require(reply)
    address(result)

def save(+db: U32, +name: String, +network: String, first: String, path: String, receive: String, change: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "INSERT INTO profiles(name,chain,network,address,path) VALUES(?,?,?,?,?)", [name, "btc", network, first, path ++ "/0/0"])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS descriptors(name TEXT PRIMARY KEY NOT NULL, receive TEXT NOT NULL, change TEXT NOT NULL)", [])
    Store.execute(db, "INSERT INTO descriptors(name,receive,change) VALUES(?,?,?)", [name, receive, change])
    Store.finish(db)
    IO.print("Imported Bitcoin receive and change descriptors")

def accept(file: String, +name: String, +network: String, port: String, cookie: String, +receive: String, +change: String, +fp: String, +path: String, +xpub: String) -> IO(Unit):
  +net = Bool.pick(Addr.Network, String.eq(network, "mainnet"), Addr.Main{}, Addr.Signet{})
  do IO<Unit>:
    Input.check(Profile.name_ok(name) && Nat.is_lt(0n, String.length(name)) && Nat.is_le(String.length(name), 32n), "Invalid name")
    Input.bound_path(path)
    bytes : Decode.Octets <- Input.require(Decode.Octets, Decode.hex(fp), "Invalid fingerprint")
    Input.check(String.eq(fp, Decode.hex_encode(bytes)), "Invalid fingerprint")
    +steps : List<&2, Bip.Step> <- Input.require(List<&2, Bip.Step>, Bip.path.read(path), "Invalid origin")
    tap : Bool <- Input.require(Bool, Path.kind(steps, True{}, net), "Wrong purpose, coin type or account")
    Input.check(String.eq(path, Bip.path.show(steps)) && public_key(Addr.check.split(xpub), steps, net), "Expected an account public key")
    +prefix : String = Descriptor.prefix(tap, fp, path, xpub)
    Input.check(String.eq(receive, Descriptor.branch(prefix, "0")) && String.eq(change, Descriptor.branch(prefix, "1")), "Invalid descriptor pair or checksum")
    +node : Core.Node <- Core.connect(network, port, cookie)
    +first : String <- derive(node, receive, 0n)
    internal : String <- derive(node, change, 0n)
    _ : Account.Account <- Input.require(Account.Account, Account.inspect("btc", network, first), "Invalid receive address")
    _ : Account.Account <- Input.require(Account.Account, Account.inspect("btc", network, internal), "Invalid change address")
    db : U32 <- Store.open(file)
    save(db, name, network, first, path, receive, change)

def parts(fields: List<&2, String>, file: String, name: String, network: String, port: String, cookie: String, receive: String, change: String) -> IO(Unit):
  match fields:
    case [+origin, suffix]:
      offset = Bool.pick(Nat, String.starts_with(origin, "tr(["), 4n, 6n)
      +source = String.drop(origin, offset)
      accept(file, name, network, port, cookie, receive, change, String.take(source, 8n), "m" ++ String.drop(source, 8n), String.take(suffix, 111n))
    case _:
      IO.die(Unit, 1, "Expected a receive descriptor with key origin")

def load(file: String, name: String, network: String, port: String, cookie: String, +receive: String, +change: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(receive), 180n) && Nat.is_le(String.length(change), 180n), "Descriptor too long")
    parts(String.split(receive, ']'), file, name, network, port, cookie, receive, change)
