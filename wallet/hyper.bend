import Base
import ./snapshot.bend as Snapshot
import ./core.bend as Core
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./store.bend as Store
import ../hype/amount.bend as Amount
import ../hype/asset.bend as Asset
import ../hype/intent.bend as I
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-int@0.2.0.0/int.bend as Int

def post(node: Core.Node, path: String, data: Json.Val) -> IO(String):
  Core.Node{url, auth} = node
  do IO<String>:
    reply : Core.Reply <- Core.post(Core.Node{url ++ path, auth}, data, 10, False{}, False{})
    result : Json.Val <- Rpc.require(reply)
    return Rpc.json(result)

def metadata(+db: U32, node: Core.Node, mainnet: Bool) -> IO(String):
  do IO<String>:
    +doc : String <- post(node, "info", Json.Obj{[(Json.utf8("type"), W.string("spotMeta"))]})
    +item : String <- Store.scalar(db, "SELECT min(value) FROM json_each(?,'$.tokens') WHERE value->>'name'='HYPE' HAVING count(*)=1", [doc])
    token : String <- Store.scalar(db, "SELECT 'HYPE:'||lower(?1->>'tokenId')", [item])
    scale : String <- Store.scalar(db, "SELECT ?1->'weiDecimals'", [item])
    decimals : Nat <- Input.require(Nat, Nat.read(scale), "Invalid HYPE decimals")
    Input.check(Asset.accepts(mainnet, token, decimals), "Wrong HyperCore HYPE token or decimals")
    Store.scalar(db, "SELECT ?1->'index' WHERE json_type(?1,'$.index')='integer' AND ?1->>'index'>=0", [item])

def state(node: Core.Node, user: String) -> IO(String):
  post(node, "info", Json.Obj{[(Json.utf8("type"), W.string("spotClearinghouseState")), (Json.utf8("user"), W.string(user))]})

# HyperCore omits evmEscrows when nothing is held.
def escrowed(db: U32, doc: String, index: String) -> IO(Int.U64):
  do IO<Int.U64>:
    total : String <- Store.scalar(db, "SELECT CASE WHEN coalesce(json_type(?1,'$.evmEscrows'),'array')<>'array' THEN 'invalid' WHEN count(*)=0 THEN '0' WHEN count(*)=1 AND min(value->>'coin')='HYPE' AND min(value->'token')=?2 AND min(json_type(value,'$.total'))='text' THEN min(value->>'total') ELSE 'invalid' END FROM json_each(?1,'$.evmEscrows') WHERE value->>'coin'='HYPE' OR value->'token'=?2", [doc, index])
    Input.require(Int.U64, Amount.decode(total), "Invalid HYPE escrow")

def available(+db: U32, doc: String, index: String) -> IO(Maybe<&2, Int.U64>):
  do IO<Maybe<&2, Int.U64>>:
    +balance : String <- Store.scalar(db, "SELECT coalesce(min(value),'{\"total\":\"0\",\"hold\":\"0\"}') FROM json_each(?1,'$.balances') WHERE value->>'coin'='HYPE' OR value->'token'=?2 HAVING json_type(?1,'$.balances')='array' AND (count(*)=0 OR (count(*)=1 AND min(value)->>'coin'='HYPE' AND min(value)->'token'=?2))", [doc, index])
    t : String <- Store.scalar(db, "SELECT ?1->>'total' WHERE json_type(?1,'$.total')='text'", [balance])
    h : String <- Store.scalar(db, "SELECT ?1->>'hold' WHERE json_type(?1,'$.hold')='text'", [balance])
    return Amount.spendable(Amount.decode(t), Amount.decode(h))

def ledger(node: Core.Node, user: String, start: Nat) -> IO(String):
  post(node, "info", Json.Obj{[(Json.utf8("type"), W.string("userNonFundingLedgerUpdates")), (Json.utf8("user"), W.string(user)), (Json.utf8("startTime"), W.number(start))]})

def show(+db: U32, +name: String) -> IO(Unit):
  do IO<Unit>:
    account : String <- Store.scalar(db, "SELECT token||char(10)||'Available (10^-8 HYPE): '||units||CASE escrow WHEN '0' THEN '' ELSE char(10)||'In escrow until the account is activated (10^-8 HYPE): '||escrow END||char(10)||'Transfer history: '||coverage FROM hyper_snapshots WHERE name=?", [name])
    rows : String <- Store.scalar(db, "SELECT coalesce(group_concat(line,char(10)),'-') FROM (SELECT time||' '||hash||' '||sender||' -> '||destination||' '||amount||' HYPE' AS line FROM hyper_history WHERE name=? ORDER BY time DESC,hash)", [name])
    Store.finish(db)
    IO.print(account ++ "\n" ++ rows)

def local(file: String, +name: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.snapshot(file, name, "hyper-sync")
    show(db, name)

def run(file: String, +name: String, port: String, +since: String) -> IO(Unit):
  do IO<Unit>:
    +start : Nat <- Input.require(Nat, Nat.read(since), "Invalid start time")
    Input.check(String.eq(since, Nat.show(start)), "Invalid start time")
    +db : U32 <- Store.open(file)
    network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='hype' AND network IN ('mainnet','testnet')", [name])
    +main : Bool = String.eq(network, "mainnet")
    +user : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
    +node : Core.Node <- Rpc.loopback(port)
    +index : String <- metadata(db, node, main)
    +spot : String <- state(node, user)
    funds : Maybe<&2, Int.U64> <- available(db, spot, index)
    balance : Int.U64 <- Input.require(Int.U64, funds, "Invalid HYPE total or hold")
    held : Int.U64 <- escrowed(db, spot, index)
    units : String = Int.U64.show(balance)
    +doc : String <- ledger(node, user, start)
    Store.execute(db, "DROP TABLE IF EXISTS hyper_accounts", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS hyper_snapshots(name TEXT PRIMARY KEY,token TEXT,idx TEXT,units TEXT,escrow TEXT,coverage TEXT)", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS hyper_history(name TEXT,time INTEGER,hash TEXT,sender TEXT,destination TEXT,amount TEXT,PRIMARY KEY(name,hash))", [])
    length : String <- Store.scalar(db, "SELECT CAST(json_array_length(?1) AS TEXT) WHERE json_type(?1)='array' AND NOT EXISTS(SELECT 1 FROM json_each(?1) WHERE json_type(value,'$.delta.type') IS NOT 'text' OR json_type(value,'$.time') IS NOT 'integer' OR value->>'time'<CAST(?2 AS INTEGER))", [doc, since])
    rows : Nat <- Input.require(Nat, Nat.read(length), "Invalid ledger length")
    Store.execute(db, "DELETE FROM hyper_history WHERE name=?", [name])
    Store.execute(db, "INSERT INTO hyper_history SELECT ?1,value->>'time',value->>'hash',lower(value->>'$.delta.user'),lower(value->>'$.delta.destination'),value->>'$.delta.amount' FROM json_each(?2) WHERE value->>'$.delta.type'='spotTransfer' AND value->>'$.delta.token'='HYPE' AND (lower(value->>'$.delta.user')=?3 OR lower(value->>'$.delta.destination')=?3)", [name, doc, user])
    Store.refresh_column(db, "hyper_snapshots")
    Store.execute(db, "INSERT OR REPLACE INTO hyper_snapshots VALUES(?,?,?,?,?,?,unixepoch())", Snapshot.hyper(name, main, index, units, Int.U64.show(held), start, rows))
    show(db, name)
