import Base
import ./approval.bend as A
import ./rpc.bend as Rpc
import ./core.bend as Core
import ./watch.bend as W
import ./store.bend as Store
import ./evm-domain.bend as D
import ../evm/intent.bend as Intent
import ../input.bend as Input
import ../decoding.bend as Decode
import ../amount.bend as Amount
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def network(domain: String) -> IO(Intent.Network):
  match domain:
    case "eth:mainnet":
      IO.pure(Intent.Network, Intent.Ethereum{})
    case "eth:sepolia":
      IO.pure(Intent.Network, Intent.Sepolia{})
    case "hype:mainnet":
      IO.pure(Intent.Network, Intent.HyperEVMMainnet{})
    case "hype:testnet":
      IO.pure(Intent.Network, Intent.HyperEVM{})
    case _:
      IO.die(Intent.Network, 1, "Expected Ethereum or HyperEVM profile")

def text(m: Maybe<&1, Json.Val>) -> IO(String):
  match m:
    case Some{Json.Str{b}}:
      IO.pure(String, Bytes.to_string(b))
    case _:
      IO.die(String, 1, "Invalid EVM response")

def hash(+s: String) -> IO(String):
  do IO<String>:
    Input.check(Nat.is_eq(String.length(s), 66n) && String.starts_with(s, "0x"), "Expected a 32-byte hash")
    _ : Decode.Octets <- Input.require(Decode.Octets, Decode.hex(String.drop(s, 2n)), "Invalid block hash")
    return Decode.hex_text(s)

def parse_quantity(+mode: A.Mode, +s: String) -> IO(Decode.Octets):
  +digits = String.drop(s, 2n)
  +len = String.length(digits)
  do IO<Decode.Octets>:
    A.check(mode, String.starts_with(s, "0x") && Nat.is_lt(0n, len) && Nat.is_le(len, 64n) && (Nat.is_eq(len, 1n) || Bool.not(String.starts_with(digits, "0"))), "Invalid EVM quantity")
    A.require(Decode.Octets, mode, Decode.hex(Bool.pick(String, Nat.is_eq(Nat.mod(len, 2n), 1n), "0", "") ++ digits), "Invalid EVM quantity")

def quantity(s: String) -> IO(Decode.Octets):
  parse_quantity(A.Human{}, s)

def decimal(s: String) -> IO(String):
  do IO<String>:
    bytes : Decode.Octets <- quantity(s)
    return Amount.decimal(bytes)

def block(node: Core.Node, tag: String) -> IO(String):
  do IO<String>:
    header : Json.Val <- Rpc.get(node, "eth_getBlockByNumber", [W.string(tag), Json.Flag{False{}}])
    value : String <- text(Json.get(header, "hash"))
    hash(value)

def header(reply: Core.Reply, +why: String) -> IO(String):
  match reply:
    case Done{value}:
      do IO<String>:
        +doc : String = Rpc.json(value)
        Input.check(Bool.not(String.eq(doc, "null")), why)
        return doc
    case Fail{Core.Rejected{}}: IO.die(String, 1, why)
    case Fail{_}: IO.die(String, 1, "Missing or invalid RPC response")

def canonical(+db: U32, +node: Core.Node, pin: String, unknown: String, stale: String) -> IO(String & String):
  do IO<String & String>:
    first : Core.Reply <- Core.request(node, "eth_getBlockByHash", [W.string(pin), Json.Flag{False{}}], 10)
    +doc : String <- header(first, unknown)
    raw : String <- Store.scalar(db, "SELECT ?->>'hash'", [doc])
    named : String <- hash(raw)
    +height : String <- Store.scalar(db, "SELECT ?->>'number'", [doc])
    _ : Decode.Octets <- quantity(height)
    second : Core.Reply <- Core.request(node, "eth_getBlockByNumber", [W.string(height), Json.Flag{False{}}], 10)
    at : String <- header(second, stale)
    value : String <- Store.scalar(db, "SELECT ?->>'hash'", [at])
    current : String <- hash(value)
    return (named, current)

def identity(hyper: Bool, db: U32, node: Core.Node, pin: String) -> IO(String & String):
  match hyper:
    case True{}:
      canonical(db, node, pin, "Unknown HyperEVM anchor. The node may have dropped an old block. Use a recent trusted block for a new profile", "HyperEVM anchor is not canonical")
    case False{}:
      do IO<String & String>:
        +root : String <- block(node, "0x0")
        return (root, root)

def matches(net: Intent.Network, pin: String, chain: String, pair: String & String) -> Bool:
  (named, current) = pair
  D.matches(net, pin, chain, named, current)

def unchanged(+tip: String, pair: String & String) -> Bool:
  (named, current) = pair
  String.eq(tip, named) && String.eq(tip, current)

def connect(db: U32, +net: Intent.Network, port: String, +pin: String) -> IO(Core.Node):
  do IO<Core.Node>:
    +node : Core.Node <- Rpc.loopback(port)
    value : Json.Val <- Rpc.get(node, "eth_chainId", [])
    +chain : String <- text(Some{value})
    +hyper : Bool = D.hyper(net)
    Input.check(Bool.not(hyper) || String.eq(D.quantity(Intent.chain(net)), chain), "Wrong EVM chain ID")
    pair : String & String <- identity(hyper, db, node, pin)
    Input.check(matches(net, pin, chain, pair), Bool.pick(String, hyper, "HyperEVM anchor is not canonical", "Wrong EVM chain ID or genesis"))
    return node

def check_tip(hyper: Bool, db: U32, node: Core.Node, +tip: String, +why: String) -> IO(Unit):
  match hyper:
    case True{}:
      do IO<Unit>:
        pair : String & String <- canonical(db, node, tip, why, why)
        Input.check(unchanged(tip, pair), why)
    case False{}:
      do IO<Unit>:
        latest : String <- block(node, "latest")
        Input.check(String.eq(tip, latest), why)

def tag(state: D.Tag) -> Json.Val:
  match state:
    case D.Latest{}: W.string("latest")
    case D.Pending{}: W.string("pending")
    case D.Pinned{tip}:
      Json.Obj{[(Json.utf8("blockHash"), W.string(tip)), (Json.utf8("requireCanonical"), Json.Flag{True{}})]}

def read(node: Core.Node, method: String, address: String, tag: Json.Val) -> IO(String):
  do IO<String>:
    value : Json.Val <- Rpc.get(node, method, [W.string(address), tag])
    s : String <- text(Some{value})
    decimal(s)

def schema(+db: U32) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_accounts(name TEXT PRIMARY KEY,genesis TEXT,tip TEXT,balance TEXT,nonce TEXT,base TEXT,coverage TEXT)", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_blocks(name TEXT,height INTEGER,hash TEXT,PRIMARY KEY(name,height))", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_transfers(name TEXT,height INTEGER,idx INTEGER,txid TEXT,sender TEXT,recipient TEXT,wei TEXT,PRIMARY KEY(name,txid))", [])

def show(+db: U32, +name: String) -> IO(Unit):
  do IO<Unit>:
    account : String <- Store.scalar(db, "SELECT 'Block: '||tip||char(10)||'Balance (wei): '||balance||char(10)||CASE chain WHEN 'hype' THEN 'Balance read at or after this block'||char(10)||'Latest nonce: ' ELSE 'Pending nonce: ' END||nonce||char(10)||'Base fee (wei): '||base||char(10)||'Top-level history: '||coverage FROM evm_accounts JOIN profiles USING(name) WHERE name=?", [name])
    history : String <- Store.scalar(db, "SELECT coalesce(group_concat(line,char(10)),'-') FROM (SELECT height||' '||txid||' '||sender||' -> '||recipient||' '||wei||' wei' AS line FROM evm_transfers WHERE name=? ORDER BY height,idx)", [name])
    Store.finish(db)
    IO.print(account ++ "\n" ++ history)

def local(file: String, name: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.open(file)
    show(db, name)
