import Base
import ./snapshot.bend as Snapshot
import ./evm.bend as E
import ./evm-domain.bend as D
import ./core.bend as Core
import ./watch.bend as W
import ./store.bend as Store
import ../evm/intent.bend as Intent
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import ./rpc.bend as Rpc

def transfers(fuel: Nat, +db: U32, +node: Core.Node, +name: String, +height: String, +block: String) -> IO(Unit):
  match fuel:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+k:
      do IO<Unit>:
        hash : String <- Store.scalar(db, "SELECT txid FROM interested LIMIT 1", [])
        +id : String <- E.hash(hash)
        value : String <- Store.scalar(db, "SELECT amount FROM interested WHERE txid=?", [id])
        amount : String <- E.decimal(value)
        receipt : Json.Val <- Rpc.get(node, "eth_getTransactionReceipt", [W.string(id)])
        status : String <- Store.scalar(db, "SELECT doc->>'status' FROM (SELECT ? AS doc) WHERE doc->>'transactionHash'=? AND doc->>'blockHash'=? AND doc->>'status' IN ('0x0','0x1')", [Rpc.json(receipt), id, block])
        Store.execute(db, "INSERT INTO evm_transfers SELECT ?,?,idx,txid,sender,recipient,? FROM interested WHERE txid=? AND ?='0x1'", [name, height, amount, id, status])
        Store.execute(db, "DELETE FROM interested WHERE txid=?", [id])
        transfers(k, db, node, name, height, block)

def index(+db: U32, +node: Core.Node, +name: String, +address: String, +block: String, +height: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "INSERT INTO evm_blocks VALUES(?,?,?)", [name, height, block])
    Store.execute(db, "INSERT INTO interested SELECT j.key,j.value->>'hash',lower(j.value->>'from'),lower(j.value->>'to'),j.value->>'value' FROM current,json_each(doc,'$.transactions') j WHERE j.value->>'value'<>'0x0' AND (lower(j.value->>'from')=? OR lower(j.value->>'to')=?)", [address, address])
    count : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM interested", [])
    n : Nat <- Input.require(Nat, Nat.read(count), "Invalid transaction count")
    transfers(n, db, node, name, height, block)

def walk(fuel: Nat, done: Maybe<&2, Bool>, +hyper: Bool, +db: U32, +node: Core.Node, +name: String, +address: String, +genesis: String, +block: String, +expected: String) -> IO(Bool):
  match fuel done:
    case _ Some{complete}:
      IO.pure(Bool, complete)
    case 0n None{}:
      IO.pure(Bool, False{})
    case 1n+k None{}:
      do IO<Bool>:
        value : Json.Val <- Rpc.get(node, "eth_getBlockByHash", [W.string(block), Json.Flag{True{}}])
        Store.execute(db, "INSERT OR REPLACE INTO current VALUES(1,?)", [Rpc.json(value)])
        number : String <- Store.scalar(db, "SELECT doc->>'number' FROM current WHERE doc->>'hash'=? AND json_type(doc,'$.transactions')='array' AND NOT EXISTS(SELECT 1 FROM json_each(doc,'$.transactions') j WHERE j.type<>'object' OR j.value->>'blockHash' IS NOT ? OR j.value->>'from' IS NULL OR j.value->>'value' IS NULL OR j.value->>'hash' IS NULL)", [block, block])
        +height : String <- E.decimal(number)
        +n : Nat <- Input.require(Nat, Nat.read(height), "Invalid block height")
        Input.check(String.eq(expected, "") || String.eq(expected, height), "Incomplete EVM block sequence")
        +end : Bool = D.complete(n, block, genesis)
        Input.check(hyper || end || Nat.is_lt(0n, n), "Invalid EVM genesis")
        parent : String <- Store.scalar(db, "SELECT doc->>'parentHash' FROM current", [])
        prior : String <- E.hash(parent)
        index(db, node, name, address, block, height)
        result : Maybe<&2, Bool> = Bool.pick(Maybe<&2, Bool>, Nat.is_eq(n, 0n), Some{end}, None{})
        walk(k, result, hyper, db, node, name, address, genesis, prior, Nat.show(Nat.sub(n, 1n)))

def run(file: String, +name: String, port: String, root: String, +window: String) -> IO(Unit):
  do IO<Unit>:
    +count : Nat <- Input.require(Nat, Nat.read(window), "Expected block count")
    Input.check(Nat.is_lt(0n, count) && Nat.is_le(count, 10000n) && String.eq(window, Nat.show(count)), "Use 1 to 10000 blocks")
    +genesis : String <- E.hash(root)
    +db : U32 <- Store.open(file)
    E.schema(db)
    domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
    +net : Intent.Network <- E.network(domain)
    +address : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=? AND NOT EXISTS(SELECT 1 FROM evm_accounts WHERE name=? AND genesis<>?)", [name, name, genesis])
    +node : Core.Node <- E.connect(db, net, port, genesis)
    +tip : String <- E.block(node, "latest")
    balance : String <- E.read(node, "eth_getBalance", address, E.tag(D.state_tag(net, Some{tip})))
    nonce : String <- E.read(node, "eth_getTransactionCount", address, E.tag(D.state_tag(net, None{})))
    header : Json.Val <- Rpc.get(node, "eth_getBlockByHash", [W.string(tip), Json.Flag{False{}}])
    Store.execute(db, "CREATE TEMP TABLE current(id INTEGER PRIMARY KEY,doc TEXT)", [])
    Store.execute(db, "CREATE TEMP TABLE interested(idx INTEGER,txid TEXT PRIMARY KEY,sender TEXT,recipient TEXT,amount TEXT)", [])
    Store.execute(db, "INSERT INTO current VALUES(1,?)", [Rpc.json(header)])
    at : String <- Store.scalar(db, "SELECT doc->>'number' FROM current WHERE doc->>'hash'=?", [tip])
    raw : String <- Store.scalar(db, "SELECT doc->>'baseFeePerGas' FROM current", [])
    base : String <- E.decimal(raw)
    Store.execute(db, "DELETE FROM evm_transfers WHERE name=?", [name])
    Store.execute(db, "DELETE FROM evm_blocks WHERE name=?", [name])
    coverage : Bool <- walk(count, None{}, D.hyper(net), db, node, name, address, genesis, tip, "")
    canonical : String <- E.block(node, at)
    Input.check(String.eq(tip, canonical), "EVM chain changed during sync")
    Store.refresh_column(db, "evm_accounts")
    Store.execute(db, "INSERT OR REPLACE INTO evm_accounts VALUES(?,?,?,?,?,?,?,unixepoch())", Snapshot.evm(name, genesis, tip, balance, nonce, base, coverage))
    E.show(db, name)
