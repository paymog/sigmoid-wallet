import Base
import ./control.bend as C
import ./store.bend as Store
import ./tracking.bend as Tracking
import ../input.bend as Input

def schema(db: U32) -> IO(Unit):
  Store.execute(db, "CREATE TABLE IF NOT EXISTS frozen(name TEXT,point TEXT,PRIMARY KEY(name,point))", [])

def rules(+db: U32, name: String, allowed: Maybe<&2, C.Points>) -> IO(C.Rules):
  do IO<C.Rules>:
    schema(db)
    points : String <- Store.scalar(db, "SELECT coalesce(group_concat(point,','),'') FROM frozen WHERE name=?", [name])
    return C.Rules{String.split(points, ','), allowed}

def run(+freeze: Bool, file: String, +name: String, +point: String) -> IO(Unit):
  do IO<Unit>:
    +db : U32 <- Store.snapshot(file, name, "sync")
    Tracking.schema(db)
    schema(db)
    sql : String = Bool.pick(String, freeze, "INSERT OR IGNORE INTO frozen VALUES(?,?)", "DELETE FROM frozen WHERE name=? AND point=?")
    _ : String <- Store.scalar(db, "SELECT l.txid FROM ledger l JOIN profiles p USING(name) WHERE l.name=? AND l.txid||':'||l.vout=? AND (?='release' OR (l.spender IS NULL AND NOT EXISTS(SELECT 1 FROM reservations r WHERE r.network=p.network AND r.txid=l.txid AND r.vout=l.vout)))", [name, point, Bool.pick(String, freeze, "lock", "release")])
    Store.execute(db, sql, [name, point])
    Store.finish(db)

def restrict(allowed: Maybe<&2, C.Points>, +db: U32, list: String) -> IO(Unit):
  match allowed:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{points}:
      do IO<Unit>:
        Store.execute(db, "DELETE FROM candidates WHERE instr(','||?||',',','||txid||':'||vout||',')=0", [list])
        +actual : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM candidates", [])
        Input.check(String.eq(actual, Nat.show(List.length(&2, String, points))) && Bool.not(String.eq(actual, "0")), "Stale, duplicate, frozen or unavailable outpoint")
