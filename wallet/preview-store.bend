import Base
import ./plan.bend as Plan
import ./store.bend as Store
import ../input.bend as Input

type Snapshot is Data:
  Snapshot{id: String, identity: String, version: String}

def digest(saved: Plan.Saved) -> String:
  Plan.Saved{_, _, _, _, _, _, identity} = saved
  identity

def capture(+db: U32, +id: String) -> IO(Snapshot):
  do IO<Snapshot>:
    saved : Plan.Saved <- Plan.load(db, "preview", id)
    version : String <- Store.scalar(db, "SELECT CAST(data_version AS TEXT) FROM pragma_data_version", [])
    Store.execute(db, "COMMIT", [])
    return Snapshot{id, digest(saved), version}

def save(+db: U32, snapshot: Snapshot, +report: String) -> IO(Unit):
  Snapshot{id, identity, version} = snapshot
  do IO<Unit>:
    IO.print(report)
    Store.execute(db, "BEGIN IMMEDIATE", [])
    # On the same connection this detects any intervening commit, including a plan replacement.
    current : String <- Store.scalar(db, "SELECT CAST(data_version AS TEXT) FROM pragma_data_version", [])
    Input.check(String.eq(version, current), "The wallet changed during simulation. Run the preview again.")
    Store.execute(db, "CREATE TABLE IF NOT EXISTS previews(plan TEXT PRIMARY KEY, identity TEXT, at INTEGER, report TEXT)", [])
    safe : String <- Store.scalar(db, "SELECT CAST(NOT EXISTS(SELECT 1 FROM sqlite_master WHERE lower(tbl_name)='previews' AND type IN ('trigger','view')) AS TEXT)", [])
    Input.check(String.eq(safe, "1"), "Cannot save the preview in this database.")
    Store.execute(db, "INSERT INTO previews(plan,identity,at,report) VALUES(?,?,unixepoch(),?) ON CONFLICT(plan) DO UPDATE SET identity=excluded.identity,at=excluded.at,report=excluded.report", [id, identity, report])
    Store.finish(db)
