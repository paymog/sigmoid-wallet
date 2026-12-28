import Base
import ./queries.bend as Q
import ./result.bend as R

def version(db: U32, command: String) -> IO(String):
  R.scalar(db, command, "SELECT user_version||CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='frozen') THEN 'f' ELSE '' END FROM pragma_user_version", [])

def query(command: String, frozen: Bool) -> String:
  match command:
    case "status":
      Q.status()
    case "evm-show":
      Q.evm()
    case "evm-token-show":
      Q.erc20() ++ " AND id=?2"
    case "sol-show":
      Q.sol()
    case "sol-token-show":
      Q.spl() ++ " AND id=?2"
    case "hyper-show":
      Q.hyper()
    case btc:
      Q.ledger(frozen) ++ Q.btc(btc)

def sync(command: String) -> String:
  match command:
    case "evm-show": "evm-sync"
    case "evm-token-show": "evm-token"
    case "sol-show": "sol-sync"
    case "sol-token-show": "sol-token"
    case "hyper-show": "hyper-sync"
    case _: "sync"

def addresses(+db: U32, +name: String) -> IO(String):
  do IO<String>:
    chain : String <- R.scalar(db, "addresses", "SELECT chain FROM profiles WHERE name=?", [name])
    R.require(String.eq(chain, "btc"), "addresses", "unsupported", "Only Bitcoin accounts have reserved addresses")
    +tables : String <- R.scalar(db, "addresses", "SELECT CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='receive_addresses') THEN 'saved' " ++
      "WHEN (SELECT count(*) FROM sqlite_master WHERE name IN ('cursors','descriptors'))=2 THEN 'legacy' ELSE 'empty' END", [])
    Bool.pick(Unit -> IO(String), String.eq(tables, "empty"), _ => IO.pure(String, "{\"addresses\":[]}"), _ => R.scalar(db, "addresses", Q.addresses(String.eq(tables, "saved")), [name]))(Unit{})

def report(db: U32, command: String) -> IO(String):
  match command:
    case "history":
      R.scalar(db, "history", "SELECT CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='tracked') THEN 'history' ELSE 'outputs' END", [])
    case other:
      IO.pure(String, other)

def snapshot(+db: U32, +command: String, +name: String, rest: List<&2, String>, frozen: Bool) -> IO(String):
  do IO<String>:
    R.snapshot(~(handle => cmd => sql => args => R.scalar(handle, cmd, sql, args)), db, command, name, sync(command))
    report_name : String <- report(db, command)
    R.scalar(db, command, query(report_name, frozen), Con{name, rest})
