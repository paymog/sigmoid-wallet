import Base
import ./result.bend as R
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL
import ../input.bend as Input

def bind(values: List<&2, String>, +stmt: U32, +i: U32) -> IO(Unit):
  match values:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{value, rest}:
      do IO<Unit>:
        IO.try(Unit, SQL.stmt.bind.text(stmt, i, value))
        bind(rest, stmt, U32.add(i, 1))

def prepare(db: U32, sql: String, values: List<&2, String>) -> IO(U32):
  do IO<U32>:
    +stmt : U32 <- IO.try(U32, SQL.stmt.prepare(db, sql))
    bind(values, stmt, 1)
    return stmt

def execute(db: U32, sql: String, values: List<&2, String>) -> IO(Unit):
  do IO<Unit>:
    +stmt : U32 <- prepare(db, sql, values)
    _: Bool <- IO.try(Bool, SQL.stmt.step(stmt))
    IO.try(Unit, SQL.stmt.finalize(stmt))

def scalar(db: U32, sql: String, values: List<&2, String>) -> IO(String):
  do IO<String>:
    +stmt : U32 <- prepare(db, sql, values)
    row : Bool <- IO.try(Bool, SQL.stmt.step(stmt))
    Input.check(row, "No matching public profile on this chain and network")
    value : String <- IO.try(String, SQL.stmt.column.text(stmt, 0))
    IO.try(Unit, SQL.stmt.finalize(stmt))
    return value

def add_column(+db: U32, +table: String, +column: String, kind: String) -> IO(Unit):
  do IO<Unit>:
    count : String <- scalar(db, "SELECT CAST(count(*) AS TEXT) FROM pragma_table_info(?) WHERE name=?", [table, column])
    Bool.pick(Unit -> IO(Unit), String.eq(count, "0"), _ => execute(db, "ALTER TABLE " ++ table ++ " ADD COLUMN " ++ column ++ " " ++ kind, []), _ => IO.pure(Unit, Unit{}))(Unit{})

def refresh_column(db: U32, table: String) -> IO(Unit):
  add_column(db, table, "refreshed_at", "INTEGER")

def payment_check(submit: Bool, +db: U32, +table: String, clause: String, value: String) -> IO(Unit):
  match submit:
    case True{}: IO.pure(Unit, Unit{})
    case False{}:
      do IO<Unit>:
        refresh_column(db, table)
        execute(db, "UPDATE " ++ table ++ " SET refreshed_at=unixepoch() WHERE " ++ clause, [value])

def schema(version: String, +db: U32) -> IO(Unit):
  match version:
    case "0":
      do IO<Unit>:
        execute(db, "CREATE TABLE profiles(name TEXT PRIMARY KEY NOT NULL, chain TEXT NOT NULL, network TEXT NOT NULL, address TEXT NOT NULL, path TEXT NOT NULL)", [])
        execute(db, "CREATE TABLE selected(chain TEXT NOT NULL, network TEXT NOT NULL, name TEXT NOT NULL, PRIMARY KEY(chain, network))", [])
        execute(db, "PRAGMA user_version = 1", [])
    case "1":
      IO.pure(Unit, Unit{})
    case _:
      IO.die(Unit, 1, "Unsupported wallet database version")

def acquire(+file: String, wait_ms: U32) -> IO(U32):
  do IO<U32>:
    Input.check(Bool.not(String.eq(file, "") || String.eq(file, ":memory:")), "Specify a persistent wallet database")
    +db : U32 <- IO.try(U32, SQL.db.open(file))
    execute(db, "PRAGMA busy_timeout=" ++ U32.show(wait_ms), [])
    execute(db, "BEGIN IMMEDIATE", [])
    version : String <- scalar(db, "SELECT CAST(user_version AS TEXT) FROM pragma_user_version", [])
    schema(version, db)
    return db

def open(file: String) -> IO(U32):
  acquire(file,5000)

def get(db: U32, command: String, sql: String, values: List<&2, String>) -> IO(String):
  scalar(db, sql, values)

# A caller that owns the transaction must commit the plan and its request binding together.
type Target is Data:
  Standalone{file: String}
  Transaction{db: U32}

def begin(target: Target) -> IO(U32):
  match target:
    case Standalone{file}: open(file)
    case Transaction{db}: IO.pure(U32,db)

def payment(target: Target, name: String, sync: String) -> IO(U32):
  do IO<U32>:
    +db : U32 <- begin(target)
    R.snapshot(~get,db,"",name,sync)
    return db

def snapshot(file: String, name: String, sync: String) -> IO(U32):
  payment(Standalone{file},name,sync)

def token(db: U32, +name: String, id: String, table: String, command: String) -> IO(Unit):
  do IO<Unit>:
    saved : Bool <- R.present(~get, db, "", table, "name=? AND id=?", [name, id])
    Input.check(saved, "No synced snapshot for " ++ name ++ ". Run " ++ command ++ " first")

def plan(file: String, +id: String, table: String) -> IO(U32):
  do IO<U32>:
    +db : U32 <- open(file)
    saved : Bool <- R.present(~get, db, "", table, "id=?", [id])
    Input.check(saved, "No plan named " ++ id)
    return db

def finish(+db: U32) -> IO(Unit):
  do IO<Unit>:
    execute(db, "COMMIT", [])
    IO.try(Unit, SQL.db.close(db))

def publish(target: Target, db: U32, output: String) -> IO(Unit):
  match target:
    case Transaction{_}: IO.pure(Unit,Unit{})
    case Standalone{_}:
      do IO<Unit>:
        finish(db)
        IO.print(output)
