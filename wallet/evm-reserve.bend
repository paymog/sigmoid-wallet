import Base
import ./evm-family.bend as F
import ./evm-domain.bend as D
import ./store.bend as Store
import ../evm/intent.bend as I

def chain(net: I.Network) -> String:
  D.quantity(I.chain(net))

def create(+db: U32) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE evm_plans(id TEXT PRIMARY KEY NOT NULL,name TEXT NOT NULL,genesis TEXT NOT NULL,sender TEXT NOT NULL,nonce TEXT NOT NULL,block TEXT,raw TEXT NOT NULL,state TEXT DEFAULT 'prepared'," ++
      "chain_id TEXT NOT NULL,original TEXT NOT NULL,kind TEXT NOT NULL CHECK(kind IN ('original','speed-up','cancellation','ambiguous')))", [])
    Store.execute(db, "CREATE UNIQUE INDEX evm_original ON evm_plans(chain_id,sender,nonce) WHERE kind='original'", [])
    Store.execute(db, "CREATE INDEX evm_slot ON evm_plans(chain_id,sender,nonce)", [])

def domain() -> String:
  "CASE p.chain||':'||p.network WHEN 'eth:mainnet' THEN ?1 WHEN 'eth:sepolia' THEN ?2 WHEN 'hype:mainnet' THEN ?3 WHEN 'hype:testnet' THEN ?4 WHEN 'base:mainnet' THEN ?5 WHEN 'base:sepolia' THEN ?6 END"

def networks(rest: List<&2, String>) -> List<&2, String>:
  chain(I.Ethereum{}) <> chain(I.Sepolia{}) <> chain(I.HyperEVMMainnet{}) <> chain(I.HyperEVM{}) <> chain(I.BaseMainnet{}) <> chain(I.BaseSepolia{}) <> rest

def schema(version: String, +db: U32) -> IO(Unit):
  match version:
    case "new": create(db)
    case "legacy":
      do IO<Unit>:
        Store.execute(db, "ALTER TABLE evm_plans RENAME TO old_evm_plans", [])
        create(db)
        Store.execute(db, "WITH old AS (SELECT e.*," ++ domain() ++ " AS chain_id FROM old_evm_plans e LEFT JOIN profiles p ON p.name=e.name AND lower(p.address)=e.sender) " ++
          "INSERT INTO evm_plans(id,name,genesis,sender,nonce,block,raw,state,chain_id,original,kind) SELECT id,name,genesis,sender,nonce,block,raw,state,chain_id,id," ++
          "CASE WHEN count(*) OVER (PARTITION BY chain_id,sender,nonce)=1 THEN 'original' ELSE 'ambiguous' END FROM old", networks([]))
        Store.execute(db, "DROP TABLE old_evm_plans", [])
    case _: IO.pure(Unit, Unit{})

def slot(+text: String) -> F.Slot:
  match text:
    case SNil{}: F.Free{}
    case SCon{_, rest}: Bool.pick(F.Slot, String.starts_with(text, "!"), F.Invalid{rest}, F.Reserved{rest})

def require(decision: F.Decision) -> IO(Unit):
  match decision:
    case F.Admit{}: IO.pure(Unit, Unit{})
    case F.Refuse{reason}: IO.die(Unit, 1, reason)

def migrate(+db: U32) -> IO(Unit):
  do IO<Unit>:
    version : String <- Store.scalar(db, "SELECT CASE WHEN count(*)=0 THEN 'new' WHEN max(name='kind')=0 THEN 'legacy' ELSE 'current' END FROM pragma_table_info('evm_plans')", [])
    schema(version, db)
    Store.add_column(db, "evm_plans", "fee_cap", "TEXT")

def admit(+db: U32, +network: String, +sender: String, +nonce: String, id: String, role: F.Role) -> IO(Unit):
  do IO<Unit>:
    text : String <- Store.scalar(db, "SELECT CASE WHEN count(*)=0 THEN '' WHEN sum(e.kind='original')=1 AND min(e.original)=max(e.original) " ++
      "AND min(e.kind<>'ambiguous' AND (e.kind='original')=(e.id=e.original) AND lower(p.address) IS e.sender AND (" ++ domain() ++ ") IS e.chain_id) " ++
      "THEN '+'||min(e.original) ELSE '!'||group_concat(e.id,', ') END FROM evm_plans e LEFT JOIN profiles p ON p.name=e.name WHERE e.chain_id=?7 AND e.sender=?8 AND e.nonce=?9", networks([network, sender, nonce]))
    +key : F.Key = F.Nonce{network, sender, nonce}
    require(F.admit(key, slot(text), F.Candidate{key, id, role}))

def original(+db: U32, network: String, sender: String, nonce: String, id: String) -> IO(Unit):
  do IO<Unit>:
    migrate(db)
    admit(db, network, sender, nonce, id, F.Original{})
