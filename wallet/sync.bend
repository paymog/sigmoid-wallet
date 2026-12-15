import Base
import ./store.bend as Store
import ./core.bend as Core
import ./watch.bend as Watch
import ./discover.bend as Discover
import ./reorg.bend as Reorg
import ./tracking.bend as Tracking
import ../input.bend as Input
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes

def json(value: Json.Val) -> String:
  Bytes.to_string(Json.encode.bytes(value))

def page(result: Json.Val, +db: U32) -> IO(Bool):
  match result:
    case Json.Arr{Nil{}}:
      IO.pure(Bool, False{})
    case Json.Arr{xs}:
      do IO<Bool>:
        Store.execute(db, "INSERT OR IGNORE INTO wanted SELECT value->>'txid' FROM json_each(?) WHERE value->>'confirmations'>=0 AND coalesce(value->>'abandoned',0)=0", [json(Json.Arr{xs})])
        return True{}
    case _:
      IO.die(Bool, 1, "Invalid Core history page")

def pages(fuel: Nat, more: Bool, +db: U32, +node: Core.Node, +skip: Nat) -> IO(Unit):
  match fuel more:
    case _ False{}:
      IO.pure(Unit, Unit{})
    case 0n True{}:
      IO.die(Unit, 1, "Incomplete history: too many transaction pages")
    case 1n+k True{}:
      do IO<Unit>:
        result : Json.Val <- Watch.get(node, "listtransactions", [Watch.string("*"), Watch.number(16n), Watch.number(skip)])
        next : Bool <- page(result, db)
        pages(k, next, db, node, Nat.add(16n, skip))

def pending(check: String, +db: U32, node: Core.Node, +id: String) -> IO(Unit):
  match check:
    case "0":
      do IO<Unit>:
        prev : String <- Store.scalar(db, "SELECT json_extract(doc,'$.decoded.vin[0].txid') FROM observed WHERE txid=?", [id])
        index : String <- Store.scalar(db, "SELECT CAST(json_extract(doc,'$.decoded.vin[0].vout') AS TEXT) FROM observed WHERE txid=?", [id])
        vout : Nat <- Reorg.number(index)
        result : Json.Val <- Watch.get(node, "gettxspendingprevout", [Json.Arr{[Json.Obj{[(Json.utf8("txid"), Watch.string(prev)), (Json.utf8("vout"), Watch.number(vout))]}]}])
        Store.execute(db, "DELETE FROM observed WHERE txid=? AND txid IS NOT json_extract(?,'$[0].spendingtxid')", [id, json(result)])
    case _:
      IO.pure(Unit, Unit{})

def fetch(fuel: Nat, +db: U32, +node: Core.Node) -> IO(Unit):
  match fuel:
    case 0n:
      IO.pure(Unit, Unit{})
    case 1n+k:
      do IO<Unit>:
        +id : String <- Store.scalar(db, "SELECT txid FROM wanted LIMIT 1", [])
        result : Json.Val <- Watch.get(node, "gettransaction", [Watch.string(id), Json.Flag{False{}}, Json.Flag{True{}}])
        Store.execute(db, "INSERT INTO observed SELECT ?,doc FROM (SELECT ? AS doc) WHERE doc->>'txid'=? AND doc->>'decoded' IS NOT NULL AND doc->>'confirmations'>=0", [id, json(result), id])
        depth : String <- Store.scalar(db, "SELECT CAST(doc->>'confirmations' AS TEXT) FROM observed WHERE txid=?", [id])
        pending(depth, db, node, id)
        Store.execute(db, "DELETE FROM wanted WHERE txid=?", [id])
        fetch(k, db, node)

def stage(+db: U32, +node: Core.Node, name: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TEMP TABLE wanted(txid TEXT PRIMARY KEY NOT NULL)", [])
    Store.execute(db, "CREATE TEMP TABLE observed(txid TEXT PRIMARY KEY, doc TEXT NOT NULL)", [])
    pages(1000000n, True{}, db, node, 0n)
    size : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM wanted", [])
    n : Nat <- Input.require(Nat, Nat.read(size), "Invalid history count")
    fetch(n, db, node)
    Reorg.reconcile(db, name, node)
    Store.execute(db, "CREATE TEMP TABLE spends AS SELECT value->>'txid' AS prev,value->>'vout' AS idx,txid AS spender FROM observed,json_each(doc,'$.decoded.vin') WHERE value->>'txid' IS NOT NULL", [])
    Store.execute(db, "CREATE UNIQUE INDEX spends_by_prev ON spends(prev,idx)", [])

def publish(+db: U32, +name: String, +tip: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS ledger(name TEXT,txid TEXT,vout INTEGER,sats INTEGER NOT NULL CHECK(sats BETWEEN 0 AND 2100000000000000),address TEXT NOT NULL,depth INTEGER NOT NULL,status TEXT NOT NULL,spender TEXT,PRIMARY KEY(name,txid,vout))", [])
    Store.execute(db, "DELETE FROM ledger WHERE name=?", [name])
    Store.execute(db, "INSERT INTO ledger SELECT d.name,o.txid,v.key,CAST(replace(v.value->'value','.','') AS INTEGER),a.address,o.doc->>'confirmations',CASE WHEN s.spender IS NOT NULL THEN 'spent' WHEN o.doc->>'confirmations'=0 THEN 'pending' WHEN o.doc->>'generated'=1 AND o.doc->>'confirmations'<=100 THEN 'immature' ELSE 'confirmed' END,s.spender FROM observed o,json_each(o.doc,'$.decoded.vout') v JOIN activity a ON a.address=json_extract(v.value,'$.scriptPubKey.address') JOIN descriptors d ON a.desc IN (d.receive,d.change) LEFT JOIN spends s ON s.prev=o.txid AND s.idx=v.key WHERE d.name=?", [name])
    Store.execute(db, "INSERT OR REPLACE INTO checkpoints VALUES(?,?)", [name, tip])

def run(+file: String, +name: String, +network: String, +port: String, +cookie: String, +wallet: String, +birthday: String, +gap: String) -> IO(Unit):
  do IO<Unit>:
    Discover.run(file, name, network, port, cookie, wallet, birthday, gap)
    core : Core.Node <- Core.connect(network, port, cookie)
    +node : Core.Node <- Watch.wallet(core, wallet)
    +tip : String <- Watch.tip(node)
    +db : U32 <- Store.open(file)
    +stamp : String = tip ++ ":" ++ birthday ++ ":" ++ gap ++ ":" ++ wallet
    count : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM descriptors d JOIN scans s ON s.desc IN (d.receive,d.change) WHERE d.name=? AND s.complete=1 AND s.stamp=?", [name, stamp])
    Input.check(String.eq(count, "2"), "Incomplete scan. Run sync again")
    stage(db, node, name)
    Discover.check_tip(node, tip)
    publish(db, name, tip)
    Tracking.record(db, name)
    Store.finish(db)
    IO.print("Synced " ++ tip)
