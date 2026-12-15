import Base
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

def get(node: Core.Node, method: String, params: List<&1, Json.Val>) -> IO(Json.Val):
  do IO<Json.Val>:
    result : Core.Reply <- Core.request(node, method, params, 10)
    Core.require(result)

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

def quantity(+s: String) -> IO(Decode.Octets):
  +digits = String.drop(s, 2n)
  +len = String.length(digits)
  do IO<Decode.Octets>:
    Input.check(String.starts_with(s, "0x") && Nat.is_lt(0n, len) && Nat.is_le(len, 64n) && (Nat.is_eq(len, 1n) || Bool.not(String.starts_with(digits, "0"))), "Invalid EVM quantity")
    Input.require(Decode.Octets, Decode.hex(Bool.pick(String, Nat.is_eq(Nat.mod(len, 2n), 1n), "0", "") ++ digits), "Invalid EVM quantity")

def decimal(s: String) -> IO(String):
  do IO<String>:
    bytes : Decode.Octets <- quantity(s)
    return Amount.decimal(bytes)

def block(node: Core.Node, tag: String) -> IO(String):
  do IO<String>:
    header : Json.Val <- get(node, "eth_getBlockByNumber", [W.string(tag), Json.Flag{False{}}])
    value : String <- text(Json.get(header, "hash"))
    hash(value)

def connect(net: Intent.Network, +port: String, genesis: String) -> IO(Core.Node):
  do IO<Core.Node>:
    +n : U32 <- Input.require(U32, U32.read(port), "Invalid EVM RPC port")
    Input.check(U32.is_lt(0, n) && U32.is_le(n, 65535) && String.eq(U32.show(n), port), "Invalid EVM RPC port")
    +node : Core.Node = Core.Node{"http://127.0.0.1:" ++ port ++ "/", ""}
    value : Json.Val <- get(node, "eth_chainId", [])
    chain : String <- text(Some{value})
    root : String <- block(node, "0x0")
    Input.check(D.matches(net, genesis, chain, root), "Wrong EVM chain ID or genesis")
    return node

def read(node: Core.Node, method: String, address: String, tag: Json.Val) -> IO(String):
  do IO<String>:
    value : Json.Val <- get(node, method, [W.string(address), tag])
    s : String <- text(Some{value})
    decimal(s)

def pinned(tip: String) -> Json.Val:
  Json.Obj{[(Json.utf8("blockHash"), W.string(tip)), (Json.utf8("requireCanonical"), Json.Flag{True{}})]}

def schema(+db: U32) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_accounts(name TEXT PRIMARY KEY,genesis TEXT,tip TEXT,balance TEXT,nonce TEXT,base TEXT,coverage TEXT)", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_blocks(name TEXT,height INTEGER,hash TEXT,PRIMARY KEY(name,height))", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS evm_transfers(name TEXT,height INTEGER,idx INTEGER,txid TEXT,sender TEXT,recipient TEXT,wei TEXT,PRIMARY KEY(name,txid))", [])

def show(+db: U32, +name: String) -> IO(Unit):
  do IO<Unit>:
    account : String <- Store.scalar(db, "SELECT 'Block: '||tip||char(10)||'Balance (wei): '||balance||char(10)||'Pending nonce: '||nonce||char(10)||'Base fee (wei): '||base||char(10)||'Top-level history: '||coverage FROM evm_accounts WHERE name=?", [name])
    history : String <- Store.scalar(db, "SELECT coalesce(group_concat(line,char(10)),'-') FROM (SELECT height||' '||txid||' '||sender||' -> '||recipient||' '||wei||' wei' AS line FROM evm_transfers WHERE name=? ORDER BY height,idx)", [name])
    Store.finish(db)
    IO.print(account ++ "\n" ++ history)

def local(file: String, name: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.open(file)
    show(db, name)
