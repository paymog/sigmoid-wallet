import Base
import ./store.bend as Store
import ./status.bend as Status
import ../input.bend as Input

def schema(+db: U32) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS plans(id TEXT PRIMARY KEY,name TEXT NOT NULL,network TEXT NOT NULL,tip TEXT NOT NULL,recipients TEXT NOT NULL,rate TEXT NOT NULL,cap TEXT NOT NULL,psbt TEXT NOT NULL,state TEXT NOT NULL DEFAULT 'prepared')", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS reservations(network TEXT,txid TEXT,vout INTEGER,plan TEXT NOT NULL,PRIMARY KEY(network,txid,vout))", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS settled(name TEXT,network TEXT,txid TEXT,vout INTEGER,plan TEXT,PRIMARY KEY(network,txid,vout,plan))", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS submissions(plan TEXT PRIMARY KEY,txid TEXT NOT NULL)", [])

def reconcile(+db: U32, +name: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TEMP TABLE mined_spends AS SELECT prev,idx FROM spends JOIN observed ON spender=txid WHERE doc->>'confirmations'>0", [])
    Store.execute(db, "INSERT INTO reservations SELECT network,txid,vout,plan FROM settled s WHERE name=? AND NOT EXISTS(SELECT 1 FROM mined_spends m WHERE m.prev=s.txid AND m.idx=s.vout)", [name])
    Store.execute(db, "DELETE FROM settled WHERE name=? AND NOT EXISTS(SELECT 1 FROM mined_spends m WHERE m.prev=settled.txid AND m.idx=settled.vout)", [name])
    Store.execute(db, "INSERT INTO settled SELECT p.name,r.network,r.txid,r.vout,r.plan FROM reservations r JOIN plans p ON p.id=r.plan JOIN mined_spends m ON m.prev=r.txid AND m.idx=r.vout WHERE p.name=?", [name])
    Store.execute(db, "DELETE FROM reservations WHERE EXISTS(SELECT 1 FROM settled s WHERE s.name=? AND s.plan=reservations.plan AND s.txid=reservations.txid AND s.vout=reservations.vout)", [name])

def record(+db: U32, +name: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS tracked(name TEXT,txid TEXT,inputs TEXT,prior INTEGER,depth INTEGER,pool INTEGER,rival TEXT,confirmed INTEGER,PRIMARY KEY(name,txid))", [])
    schema(db)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS replacements(parent TEXT,child TEXT PRIMARY KEY)", [])
    Store.execute(db, "WITH RECURSIVE roots(id,root) AS (SELECT id,id FROM plans WHERE name=? UNION SELECT id,parent FROM roots JOIN replacements ON child=root), " ++
      "inputs AS (SELECT plan,txid,vout FROM reservations UNION ALL SELECT plan,txid,vout FROM settled) " ++
      "INSERT OR IGNORE INTO tracked SELECT p.name,s.txid,json_group_array(json_object('txid',r.txid,'vout',r.vout)),0,0,0,'',0 FROM submissions s JOIN plans p ON p.id=s.plan JOIN roots f ON f.id=p.id JOIN inputs r ON r.plan=f.root GROUP BY p.id", [name])
    Store.execute(db, "UPDATE tracked SET prior=prior OR depth>0,depth=0,pool=0,rival='',confirmed=0 WHERE name=?", [name])
    Store.execute(db, "INSERT INTO tracked SELECT ?,txid,doc->'$.decoded.vin',0,doc->>'confirmations',(doc->>'confirmations')=0,'',0 FROM observed WHERE true ON CONFLICT(name,txid) DO UPDATE SET depth=excluded.depth,pool=excluded.pool", [name])
    Store.execute(db, "UPDATE tracked AS t SET (rival,confirmed)=(SELECT spender,(o.doc->>'confirmations')>0 FROM json_each(t.inputs) i JOIN spends s ON s.prev=i.value->>'txid' AND s.idx=i.value->>'vout' JOIN observed o ON o.txid=s.spender WHERE s.spender<>t.txid ORDER BY 2 DESC,1 LIMIT 1) WHERE name=? AND depth=0 AND pool=0", [name])
    reconcile(db, name)
    Store.payment_check(False{}, db, "plans", "name=? AND id IN (SELECT plan FROM submissions)", name)

def format(parts: List<&2, String>) -> IO(String):
  match parts:
    case [depth, rival, confirmed, prior, pool]:
      do IO<String>:
        n : Nat <- Input.require(Nat, Nat.read(depth), "Invalid confirmation count")
        return Status.show(Status.classify(n, rival, String.eq(confirmed, "1"), String.eq(prior, "1"), String.eq(pool, "1")))
    case _:
      IO.die(String, 1, "Invalid transaction status")

def run(file: String, +name: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.snapshot(file, name, "sync")
    tip : String <- Store.scalar(db, "SELECT tip FROM checkpoints WHERE name=?", [name])
    result : String <- Store.scalar(db, "SELECT depth||':'||coalesce(rival,'')||':'||coalesce(confirmed,0)||':'||prior||':'||pool FROM tracked WHERE name=? AND txid=?", [name, id])
    text : String <- format(String.split(result, ':'))
    Store.finish(db)
    IO.print("Snapshot: " ++ tip ++ "\n" ++ id ++ " " ++ text)
