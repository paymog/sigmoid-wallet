import Base
import ./evm.bend as E
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./core.bend as Core
import ./store.bend as Store
import ./profile.bend as Profile
import ../evm/asset.bend as A
import ../evm/intent.bend as I
import ../input.bend as Input
import ../decoding.bend as D
import ../amount.bend as Amount
import bend-kit-json@0.7.3.3/json.bend as Json

def contract(+s: String) -> IO(String):
  do IO<String>:
    Input.check(String.starts_with(s, "0x") && Nat.is_eq(String.length(s), 42n), "Expected ERC-20 contract address")
    _ : D.Octets <- Input.require(D.Octets, D.hex(String.drop(s, 2n)), "Invalid contract address")
    return D.hex_text(s)

def call(node: Core.Node, tip: String, address: String, data: String) -> IO(String):
  do IO<String>:
    result : Json.Val <- Rpc.get(node, "eth_call", [Json.Obj{[(Json.utf8("to"), W.string(address)), (Json.utf8("data"), W.string(data))]}, E.pinned(tip)])
    E.text(Some{result})

def word(+s: String) -> IO(D.Octets):
  do IO<D.Octets>:
    Input.check(String.starts_with(s, "0x") && Nat.is_eq(String.length(s), 66n), "Expected one ABI word")
    Input.require(D.Octets, D.hex(String.drop(s, 2n)), "Invalid ABI word")

def precision(skip: Bool, node: Core.Node, block: String, address: String, +scale: String) -> IO(Unit):
  match skip:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        +n : Nat <- Input.require(Nat, Nat.read(scale), "Invalid token decimals")
        Input.check(Nat.is_le(n, 255n) && String.eq(scale, Nat.show(n)), "Expected uint8 decimals")
        raw : String <- call(node, block, address, "0x313ce567")
        value : D.Octets <- word(raw)
        Input.check(String.eq(Amount.decimal(value), scale), "Token decimals changed")

def balance(+node: Core.Node, +block: String, +address: String, +scale: String, sender: String) -> IO(D.Octets):
  do IO<D.Octets>:
    precision(String.eq(scale, "-"), node, block, address, scale)
    raw : String <- call(node, block, address, "0x70a08231" ++ String.repeat("0", 24n) ++ String.drop(sender, 2n))
    word(raw)

def show(+db: U32, name: String, id: String) -> IO(Unit):
  do IO<Unit>:
    line : String <- Store.scalar(db, "SELECT domain||' '||contract||' decimals: '||scale||' base units: '||units||' block: '||block FROM erc20 JOIN evm_accounts USING(name,genesis) WHERE name=? AND id=?", [name, id])
    Store.finish(db)
    IO.print(line)

def local(file: String, +name: String, id: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.snapshot(file, name, "evm-token")
    show(db, name, id)

def run(file: String, +name: String, port: String, +id: String, token: String, +scale: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid asset ID")
    +address : String <- contract(token)
    +db : U32 <- Store.snapshot(file, name, "evm-sync")
    +domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
    net : I.Network <- E.network(domain)
    +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
    sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS erc20(name TEXT,id TEXT,domain TEXT,genesis TEXT,contract TEXT,scale TEXT,units TEXT,block TEXT,PRIMARY KEY(name,id),UNIQUE(name,genesis,contract))", [])
    Store.execute(db, "INSERT INTO erc20(name,id,domain,genesis,contract,scale) VALUES(?,?,?,?,?,?) ON CONFLICT(name,id) DO NOTHING", [name,id,domain,root,address,scale])
    d : String <- Store.scalar(db, "SELECT domain FROM erc20 WHERE name=? AND id=? AND scale=?", [name,id,scale])
    g : String <- Store.scalar(db, "SELECT genesis FROM erc20 WHERE name=? AND id=?", [name,id])
    c : String <- Store.scalar(db, "SELECT contract FROM erc20 WHERE name=? AND id=?", [name,id])
    Input.check(A.same(A.Contract{d,g,c}, A.Contract{domain,root,address}), "Asset identity changed")
    +node : Core.Node <- E.connect(net, port, root)
    +block : String <- E.block(node, "latest")
    units : D.Octets <- balance(node, block, address, scale, sender)
    Store.execute(db, "UPDATE erc20 SET units=?,block=? WHERE name=? AND id=?", [Amount.decimal(units),block,name,id])
    show(db, name, id)
