import Base
import ./identity.bend as I
import ./result.bend as R
import ../bitcoin/tx.bend as Tx
import ../decoding.bend as D
import ../sol/build.bend as Sol
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-bytes@0.3.3.5/bytes.bend as Buffer
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

type Saved is Data:
  Saved{family: String, profile: String, state: String, plan: I.Plan, path: String, hash: String, identity: String}

def pack(pair: U32 & Array<U32>) -> Buffer.Bytes:
  (n, a) = pair
  Buffer.Bytes{n, a}

def digest(bytes: Bytes.Bytes, command: String) -> IO(String):
  Bytes.Bytes{n, a} = bytes
  do IO<String>:
    pair : U32 & Array<U32> <- R.sql(U32 & Array<U32>, command, Crypto.sha256.words(n, a))
    return D.hex_encode(Tx.of_bytes(pack(pair)))

def message(value: Maybe<&2, D.Octets>, spl: Bool, command: String) -> IO(String):
  match value:
    case None{}:
      R.fail(String, command, "storage", "Invalid saved Solana message")
    case Some{bytes}:
      IO.pure(String, Bool.pick(String, spl, "spl:", "") ++ D.base64_encode(Sol.unsigned(bytes)))

def payload(sol: Bool, +text: String, command: String) -> IO(String):
  match sol:
    case False{}:
      IO.pure(String, text)
    case True{}:
      +spl = String.starts_with(text, "spl:")
      message(D.base64(String.drop(text, Bool.pick(Nat, spl, 4n, 0n))), spl, command)

def has(+tables: String, name: String) -> Bool:
  String.contains(tables, "," ++ name ++ ",")

def candidate(exists: Bool, table: String, label: String) -> String:
  Bool.pick(String, exists, " UNION ALL SELECT '" ++ label ++ "' FROM " ++ table ++ " WHERE id=?1", "")

def families(+tables: String) -> String:
  "SELECT coalesce(group_concat(family,', '),'') FROM (SELECT '' AS family WHERE 0 AND ?1 IS NULL" ++
  candidate(has(tables, "plans"), "plans", "bitcoin") ++ candidate(has(tables, "evm_plans"), "evm_plans", "evm") ++
  candidate(has(tables, "sol_plans"), "sol_plans", "solana") ++ candidate(has(tables, "hyper_plans"), "hyper_plans", "hypercore") ++ ")"

def query(family: String, +tables: String, command: String, id: String) -> IO(String):
  match family:
    case "bitcoin":
      +tracked = has(tables, "submissions") && has(tables, "tracked")
      state = Bool.pick(String, tracked, "CASE WHEN depth>0 THEN 'mined' WHEN coalesce(rival,'')<>'' THEN CASE WHEN confirmed THEN 'conflicted' ELSE 'replaced' END WHEN pool=1 AND b.state='attempting' THEN 'pending' ELSE b.state END", "b.state")
      joins = Bool.pick(String, tracked, " LEFT JOIN submissions s ON s.plan=b.id LEFT JOIN tracked t ON t.name=b.name AND t.txid=s.txid", "")
      IO.pure(String, "SELECT p.name,p.chain,p.network,p.address,p.path," ++ state ++ ",b.psbt,'' FROM plans b JOIN profiles p USING(name,network)" ++ joins ++ " WHERE b.id=? AND p.chain='btc'")
    case "evm":
      state = Bool.pick(String, has(tables, "evm_attempts"), "CASE WHEN state='prepared' AND EXISTS(SELECT 1 FROM evm_attempts WHERE plan=e.id) THEN 'attempting' ELSE state END", "state")
      IO.pure(String, "SELECT p.name,p.chain,p.network,p.address,p.path," ++ state ++ ",e.raw,'' FROM evm_plans e JOIN profiles p USING(name) WHERE e.id=? AND p.chain IN ('eth','hype') AND lower(p.address)=e.sender")
    case "solana":
      state = Bool.pick(String, has(tables, "sol_attempts"), "coalesce((SELECT coalesce(state,'attempting') FROM sol_attempts WHERE plan=s.id),'prepared')", "'prepared'")
      IO.pure(String, "SELECT p.name,p.chain,p.network,p.address,p.path," ++ state ++ ",s.message,s.hash FROM sol_plans s JOIN profiles p USING(name,network) WHERE s.id=? AND p.chain='sol' AND p.address=s.payer")
    case "hypercore":
      IO.pure(String, "SELECT p.name,p.chain,p.network,p.address,p.path,h.state,h.action,'' FROM hyper_plans h JOIN profiles p USING(network) WHERE h.id=? AND p.chain='hype' AND lower(p.address)=h.sender")
    case "":
      R.no_plan(String, command, id)
    case names:
      R.fail(String, command, "usage", "Ambiguous plan name: " ++ names)

def load(+db: U32, +command: String, +id: String) -> IO(Saved):
  do IO<Saved>:
    +tables : String <- R.scalar(db, command, "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    +family : String <- R.scalar(db, command, families(tables), [id])
    sql : String <- query(family, tables, command, id)
    +stmt : U32 <- R.sql(U32, command, SQL.stmt.prepare(db, sql))
    R.bind([id], command, stmt, 1)
    found : Bool <- R.sql(Bool, command, SQL.stmt.step(stmt))
    R.require(found, command, "not_found", "No matching public profile for plan " ++ id)
    profile : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 0))
    chain : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 1))
    network : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 2))
    address : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 3))
    path : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 4))
    state : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 5))
    raw : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 6))
    hash : String <- R.sql(String, command, SQL.stmt.column.text(stmt, 7))
    more : Bool <- R.sql(Bool, command, SQL.stmt.step(stmt))
    R.sql(Unit, command, SQL.stmt.finalize(stmt))
    Bool.pick(Unit -> IO(Unit), more, _ => R.fail(Unit, command, "usage", "Ambiguous plan profile"), _ => IO.pure(Unit, Unit{}))(Unit{})
    stdin : String <- payload(String.eq(family, "solana"), raw, command)
    +plan : I.Plan = I.Plan{chain, network, address, id, stdin}
    identity : String <- digest(Json.utf8(I.text(plan)), command)
    return Saved{family, profile, state, plan, path, hash, identity}

def options(family: String, +path: String, hash: String) -> String:
  match family:
    case "bitcoin":
      Bool.pick(String, String.starts_with(path, "m/48'"), ",\"--account\",\"FILE\"", "")
    case other:
      Bool.pick(String, String.eq(other, "solana"), ",\"--blockhash\"," ++ R.quote(hash), "") ++ ",\"--path\"," ++ R.quote(path)

def facts(+state: String) -> String:
  +confirmed = String.eq(state, "mined") || String.starts_with(state, "confirmed at ") || String.eq(state, "confirmed") || String.eq(state, "finalized")
  seen = confirmed || String.eq(state, "submitted") || String.eq(state, "accepted") || String.eq(state, "processed") || String.eq(state, "pending") ||
         String.eq(state, "failed") || String.starts_with(state, "failed at ") || String.eq(state, "replaced") || String.eq(state, "conflicted")
  no = String.eq(state, "prepared") || String.eq(state, "abandoned") || String.eq(state, "rejected")
  ",\"state\":" ++ R.quote(state) ++ ",\"submitted\":" ++ Bool.pick(String, seen, "true", Bool.pick(String, no, "false", "null")) ++ ",\"confirmed\":" ++ Bool.pick(String, confirmed, "true", "false")

def object(saved: Saved) -> String:
  Saved{family, profile, state, I.Plan{+chain, +network, address, name, payload}, path, hash, identity} = saved
  +start = "[\"sigmoid\"," ++ R.quote(chain)
  +args = ",\"--network\"," ++ R.quote(network) ++ options(family, path, hash)
  "{\"identity\":" ++ R.quote(identity) ++ ",\"chain\":" ++ R.quote(chain) ++ ",\"network\":" ++ R.quote(network) ++
  ",\"profile\":" ++ R.quote(profile) ++ ",\"address\":" ++ R.quote(address) ++ ",\"name\":" ++ R.quote(name) ++ facts(state) ++
  ",\"payload\":" ++ R.quote(payload) ++ ",\"signer\":{\"review\":" ++ start ++ ",\"review\"" ++ args ++ "],\"sign\":" ++ start ++ ",\"sign\"" ++ args ++ ",\"--approve\",\"CODE\"]}}"

def export(db: U32, id: String) -> IO(String):
  do IO<String>:
    saved : Saved <- load(db, "plan", id)
    return object(saved)
