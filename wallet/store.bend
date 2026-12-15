import Base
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

def open(+file: String) -> IO(U32):
  do IO<U32>:
    Input.check(Bool.not(String.eq(file, "") || String.eq(file, ":memory:")), "Specify a persistent wallet database")
    +db : U32 <- IO.try(U32, SQL.db.open(file))
    execute(db, "PRAGMA busy_timeout=5000", [])
    execute(db, "BEGIN IMMEDIATE", [])
    version : String <- scalar(db, "SELECT CAST(user_version AS TEXT) FROM pragma_user_version", [])
    schema(version, db)
    return db

def finish(+db: U32) -> IO(Unit):
  do IO<Unit>:
    execute(db, "COMMIT", [])
    IO.try(Unit, SQL.db.close(db))
