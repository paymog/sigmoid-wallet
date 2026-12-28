import Base
import ./evm.bend as E
import ./allowance.bend as Allowance
import ./abi.bend as ABI
import ./allowances.bend as Allowances
import ./evm-domain.bend as Domain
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
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def contract(+s: String) -> IO(String):
  do IO<String>:
    Input.check(String.starts_with(s, "0x") && Nat.is_eq(String.length(s), 42n), "Expected ERC-20 contract address")
    _ : D.Octets <- Input.require(D.Octets, D.hex(String.drop(s, 2n)), "Invalid contract address")
    return D.hex_text(s)

def params(state: Domain.Tag, address: String, data: String) -> List<Json.Val>:
  [Json.Obj{[(Json.utf8("to"), W.string(address)), (Json.utf8("data"), W.string(data))]}, E.tag(state)]

def call(node: Core.Node, state: Domain.Tag, address: String, data: String) -> IO(String):
  do IO<String>:
    result : Json.Val <- Rpc.get(node, "eth_call", params(state,address,data))
    E.text(Some{result})

def word_error(+s: String) -> String:
  Bool.pick(String, String.starts_with(s, "0x") && Nat.is_eq(String.length(s), 66n), "Invalid ABI word", "Expected one ABI word")

def precision(skip: Bool, node: Core.Node, state: Domain.Tag, address: String, +scale: String) -> IO(Unit):
  match skip:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        +n : Nat <- Input.require(Nat, Nat.read(scale), "Invalid token decimals")
        Input.check(Nat.is_le(n, 255n) && String.eq(scale, Nat.show(n)), "Expected uint8 decimals")
        +raw : String <- call(node, state, address, "0x313ce567")
        value : String <- Input.require(String, ABI.reply(raw), word_error(raw))
        Input.check(String.eq(value, scale), "Token decimals changed")

def balance(+node: Core.Node, +state: Domain.Tag, +address: String, +scale: String, sender: String) -> IO(D.Octets):
  do IO<D.Octets>:
    precision(String.eq(scale, "-"), node, state, address, scale)
    +raw : String <- call(node, state, address, "0x70a08231" ++ String.repeat("0", 24n) ++ String.drop(sender, 2n))
    Input.require(D.Octets, ABI.decode(raw), word_error(raw))

def show(+db: U32, name: String, id: String) -> IO(Unit):
  do IO<Unit>:
    line : String <- Store.scalar(db, "SELECT domain||' '||contract||' decimals: '||scale||' base units: '||units||CASE WHEN domain LIKE 'hype:%' THEN ' balance read at or after block: ' ELSE ' block: ' END||block FROM erc20 JOIN evm_accounts USING(name,genesis) WHERE name=? AND id=?", [name, id])
    Store.finish(db)
    IO.print(line)

def local(file: String, +name: String, id: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.snapshot(file, name, "evm-token")
    show(db, name, id)

def observation(hyper: Bool, +db: U32, +node: Core.Node, name: String) -> IO(String):
  match hyper:
    case True{}:
      do IO<String>:
        +tip : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
        E.check_tip(True{}, db, node, tip, "Stale EVM snapshot. Sync again")
        return tip
    case False{}:
      E.block(node, "latest")

def run(file: String, +name: String, port: String, +id: String, token: String, +scale: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid asset ID")
    +address : String <- contract(token)
    +db : U32 <- Store.snapshot(file, name, "evm-sync")
    +domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
    +net : I.Network <- E.network(domain)
    +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
    sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS erc20(name TEXT,id TEXT,domain TEXT,genesis TEXT,contract TEXT,scale TEXT,units TEXT,block TEXT,PRIMARY KEY(name,id),UNIQUE(name,genesis,contract))", [])
    Store.execute(db, "INSERT INTO erc20(name,id,domain,genesis,contract,scale) VALUES(?,?,?,?,?,?) ON CONFLICT(name,id) DO NOTHING", [name,id,domain,root,address,scale])
    d : String <- Store.scalar(db, "SELECT domain FROM erc20 WHERE name=? AND id=? AND scale=?", [name,id,scale])
    g : String <- Store.scalar(db, "SELECT genesis FROM erc20 WHERE name=? AND id=?", [name,id])
    c : String <- Store.scalar(db, "SELECT contract FROM erc20 WHERE name=? AND id=?", [name,id])
    Input.check(A.same(A.Contract{d,g,c}, A.Contract{domain,root,address}), "Asset identity changed")
    +node : Core.Node <- E.connect(db, net, port, root)
    +block : String <- observation(Domain.hyper(net), db, node, name)
    units : D.Octets <- balance(node, Domain.state_tag(net, Some{block}), address, scale, sender)
    Store.refresh_column(db, "erc20")
    Store.execute(db, "UPDATE erc20 SET units=?,block=?,refreshed_at=unixepoch() WHERE name=? AND id=?", [Amount.decimal(units),block,name,id])
    show(db, name, id)

def answer(reply: Core.Reply) -> String:
  match reply:
    case Done{Json.Str{b}}: Bytes.to_string(b)
    case _: ""

def observe(node: Core.Node, state: Domain.Tag, address: String, owner: String, spender: String) -> IO(String):
  data = Allowance.calldata(String.drop(owner,2n),String.drop(spender,2n))
  do IO<String>:
    reply : Core.Reply <- Core.request(node,"eth_call",params(state,address,data),10)
    return answer(reply)

def read_allowance(node: Core.Node, state: Domain.Tag, address: String, owner: String, spender: String) -> IO(I.Octets):
  do IO<I.Octets>:
    raw : String <- observe(node,state,address,owner,spender)
    Input.require(I.Octets, ABI.decode(raw), "Expected one 32-byte allowance word")

def save_allowance(+db: U32, name: String, id: String, domain: String, root: String, address: String, owner: String, spender: String, amount: String, tip: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS erc20_allowances(name TEXT NOT NULL,id TEXT NOT NULL,domain TEXT NOT NULL,genesis TEXT NOT NULL,contract TEXT NOT NULL,owner TEXT NOT NULL,spender TEXT NOT NULL,units TEXT NOT NULL,block TEXT NOT NULL,refreshed_at INTEGER NOT NULL,PRIMARY KEY(name,id,spender))", [])
    Store.execute(db, "INSERT INTO erc20_allowances VALUES(?,?,?,?,?,?,?,?,?,unixepoch()) ON CONFLICT(name,id,spender) DO UPDATE SET units=excluded.units,block=excluded.block,refreshed_at=excluded.refreshed_at WHERE domain=excluded.domain AND genesis=excluded.genesis AND contract=excluded.contract AND owner=excluded.owner", [name,id,domain,root,address,owner,spender,amount,tip])
    changed : String <- Store.scalar(db, "SELECT CAST(changes() AS TEXT)", [])
    Input.check(String.eq(changed,"1"), "Saved allowance identity changed")

def allowance(file: String, +name: String, port: String, +id: String, token: String, target: String) -> IO(Unit):
  do IO<Unit>:
    +address : String <- contract(token)
    +spender : String <- contract(target)
    Input.check(Bool.not(String.eq(spender,"0x0000000000000000000000000000000000000000")), "The spender cannot be the zero address")
    +db : U32 <- Store.snapshot(file, name, "evm-sync")
    Store.token(db, name, id, "erc20", "evm-token")
    +domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
    +net : I.Network <- E.network(domain)
    +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
    +tip : String <- Store.scalar(db, "SELECT tip FROM evm_accounts WHERE name=?", [name])
    sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
    +owner : String <- contract(sender)
    _ : String <- Store.scalar(db, "SELECT id FROM erc20 WHERE name=? AND id=? AND domain=? AND genesis=? AND contract=?", [name,id,domain,root,address])
    +node : Core.Node <- E.connect(db, net, port, root)
    E.check_tip(Domain.hyper(net), db, node, tip, "Stale EVM snapshot. Sync again")
    units : I.Octets <- read_allowance(node, Domain.state_tag(net, Some{tip}), address, owner, spender)
    +amount : String = Amount.decimal(units)
    save_allowance(db,name,id,domain,root,address,owner,spender,amount,tip)
    Store.finish(db)
    IO.print(domain ++ " " ++ address ++ " owner: " ++ owner ++ " spender: " ++ spender ++ " base units: " ++ amount ++ Bool.pick(String,Domain.hyper(net)," read at or after block: "," block: ") ++ tip ++ "\n" ++ Allowances.reason())
