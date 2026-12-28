import Base
import ./queries.bend as Q
import ./result.bend as R

def version(db: U32, command: String) -> IO(String):
  R.scalar(db, command, "SELECT user_version||CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='frozen') THEN 'f' ELSE '' END FROM pragma_user_version", [])

type Snapshot is Data:
  Status{}
  Evm{}
  Erc20{}
  Sol{}
  Nonce{}
  Spl{}
  Hyper{}
  UnknownSnapshot{}

def classify(+s: String) -> Snapshot:
  Bool.pick(Snapshot,String.eq(s,"status"),Status{},
  Bool.pick(Snapshot,String.eq(s,"evm-show"),Evm{},
  Bool.pick(Snapshot,String.eq(s,"evm-token-show"),Erc20{},
  Bool.pick(Snapshot,String.eq(s,"sol-show"),Sol{},
  Bool.pick(Snapshot,String.eq(s,"sol-token-show"),Spl{},
  Bool.pick(Snapshot,String.eq(s,"sol-nonce-show"),Nonce{},
  Bool.pick(Snapshot,String.eq(s,"hyper-show"),Hyper{},UnknownSnapshot{})))))))

def query(kind: Snapshot, command: String, frozen: Bool) -> String:
  match kind:
    case Status{}:
      Q.status()
    case Evm{}:
      Q.evm()
    case Erc20{}:
      Q.erc20() ++ " AND id=?2"
    case Sol{}:
      Q.sol()
    case Nonce{}: Q.nonce()
    case Spl{}:
      Q.spl() ++ " AND id=?2"
    case Hyper{}:
      Q.hyper()
    case UnknownSnapshot{}:
      Q.ledger(frozen) ++ Q.btc(command)

def sync(kind: Snapshot) -> String:
  match kind:
    case Evm{}: "evm-sync"
    case Erc20{}: "evm-token"
    case Sol{}: "sol-sync"
    case Nonce{}: "sol-nonce"
    case Spl{}: "sol-token"
    case Hyper{}: "hyper-sync"
    case _: "sync"

def addresses(+db: U32, +name: String) -> IO(String):
  do IO<String>:
    chain : String <- R.scalar(db, "addresses", "SELECT chain FROM profiles WHERE name=?", [name])
    R.require(String.eq(chain, "btc"), "addresses", "unsupported", "Only Bitcoin accounts have reserved addresses")
    +tables : String <- R.scalar(db, "addresses", "SELECT CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='receive_addresses') THEN 'saved' " ++
      "WHEN (SELECT count(*) FROM sqlite_master WHERE name IN ('cursors','descriptors'))=2 THEN 'legacy' ELSE 'empty' END", [])
    Bool.pick(Unit -> IO(String), String.eq(tables, "empty"), _ => IO.pure(String, "{\"addresses\":[]}"), _ => R.scalar(db, "addresses", Q.addresses(String.eq(tables, "saved")), [name]))(Unit{})

def report(db: U32, +command: String) -> IO(String):
  Bool.pick(Unit -> IO(String), String.eq(command,"history"),
    _ => R.scalar(db, "history", "SELECT CASE WHEN EXISTS(SELECT 1 FROM sqlite_master WHERE name='tracked') THEN 'history' ELSE 'outputs' END", []),
    _ => IO.pure(String,command))(Unit{})

def snapshot(+db: U32, +command: String, +name: String, rest: List<&2, String>, frozen: Bool) -> IO(String):
  do IO<String>:
    R.snapshot(~(handle => cmd => sql => args => R.scalar(handle, cmd, sql, args)), db, command, name, sync(classify(command)))
    +report_name : String <- report(db, command)
    R.scalar(db, command, query(classify(report_name),report_name, frozen), Con{name, rest})
