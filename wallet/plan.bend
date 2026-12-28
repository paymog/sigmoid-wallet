import Base

import ./identity.bend as I
import ./vault-plan.bend as Vault
import ./result.bend as R
import ../bitcoin/tx.bend as Tx
import ../decoding.bend as D
import ../sol/build.bend as Sol
import ../sol/policy.bend as Policy
import ../sol/message.bend as M
import ../sol/token.bend as Token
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

def payload(sol: Bool, +text: String) -> Maybe<&2, String>:
  match sol:
    case False{}: Some{text}
    case True{}:
      +nonce = String.starts_with(text,"nonce:")
      +body = String.drop(text,Bool.pick(Nat,nonce,6n,0n))
      +spl = String.starts_with(body, "spl:")
      do Maybe<&2, String>:
        bytes : D.Octets <- D.base64(String.drop(body, Bool.pick(Nat, spl, 4n, 0n)))
        return Bool.pick(String,nonce,"nonce:","") ++ Bool.pick(String, spl, "spl:", "") ++ D.base64_encode(Sol.unsigned(bytes))

def has(+tables: String, name: String) -> Bool:
  String.contains(tables, "," ++ name ++ ",")

def candidate(exists: Bool, table: String, label: String) -> String:
  Bool.pick(String, exists, " UNION ALL SELECT '" ++ label ++ "' FROM " ++ table ++ " WHERE id=?1", "")

def families(+tables: String) -> String:
  "SELECT coalesce(group_concat(family,', '),'') FROM (SELECT '' AS family WHERE 0 AND ?1 IS NULL" ++
  candidate(has(tables, "plans"), "plans", "bitcoin") ++ candidate(has(tables, "evm_plans"), "evm_plans", "evm") ++
  candidate(has(tables, "sol_plans"), "sol_plans", "solana") ++ candidate(has(tables, "hyper_plans"), "hyper_plans", "hypercore") ++ ")"

# Keep the original names separate so Bend doesn't rebuild them at each failed character match.
def query(family: String, +tables: String) -> Maybe<&2, String>:
  match family:
    case "bitcoin":
      +tracked = has(tables, "submissions") && has(tables, "tracked")
      state = Bool.pick(String, tracked, "CASE WHEN depth>0 THEN 'mined' WHEN coalesce(rival,'')<>'' THEN CASE WHEN confirmed THEN 'conflicted' ELSE 'replaced' END WHEN pool=1 AND b.state='attempting' THEN 'pending' ELSE b.state END", "b.state")
      joins = Bool.pick(String, tracked, " LEFT JOIN submissions s ON s.plan=b.id LEFT JOIN tracked t ON t.name=b.name AND t.txid=s.txid", "")
      Some{"SELECT p.name,p.chain,p.network,p.address,p.path," ++ state ++ ",b.psbt,'' FROM plans b JOIN profiles p USING(name,network)" ++ joins ++ " WHERE b.id=? AND p.chain='btc'"}
    case "evm":
      state = Bool.pick(String, has(tables, "evm_attempts"), "CASE WHEN state='prepared' AND EXISTS(SELECT 1 FROM evm_attempts WHERE plan=e.id) THEN 'attempting' ELSE state END", "state")
      meta = Bool.pick(String,has(tables,"vault_plans"),"CASE WHEN e.raw GLOB 'vault:*' THEN " ++ Vault.metadata() ++ " ELSE '' END","''")
      base = Bool.pick(String, has(tables,"base_fees"), " OR (p.chain='base' AND EXISTS(SELECT 1 FROM base_fees f WHERE f.plan=e.id AND f.raw=e.raw AND f.block=e.block))", "")
      Some{"SELECT p.name,p.chain,p.network,p.address,p.path," ++ state ++ ",e.raw," ++ meta ++ " FROM evm_plans e JOIN profiles p USING(name) WHERE e.id=? AND (p.chain IN ('eth','hype')" ++ base ++ ") AND lower(p.address)=e.sender"}
    case "solana":
      state = Bool.pick(String, has(tables, "sol_attempts"), "coalesce((SELECT coalesce(state,'attempting') FROM sol_attempts WHERE plan=s.id),'prepared')", "'prepared'")
      Some{"SELECT p.name,p.chain,p.network,p.address,p.path," ++ state ++ ",s.message,s.hash FROM sol_plans s JOIN profiles p USING(name,network) WHERE s.id=? AND p.chain='sol' AND p.address=s.payer"}
    case "hypercore":
      Some{"SELECT p.name,p.chain,p.network,p.address,p.path,h.state,h.action,'' FROM hyper_plans h JOIN profiles p USING(network) WHERE h.id=? AND p.chain='hype' AND lower(p.address)=h.sender"}
    case _: None{}

def unique(sql: Maybe<&2, String>, names: String, command: String, id: String) -> IO(String):
  match sql names:
    case Some{text} _: IO.pure(String, text)
    case None{} "": R.no_plan(String, command, id)
    case None{} other: R.fail(String, command, "usage", "Ambiguous plan name: " ++ other)

type Read is Data:
  Loaded{saved: Saved}
  Invalid{code: String, message: String}

def identify(input: Maybe<&2, String>, family: String, profile: String, state: String, chain: String, network: String, address: String, id: String, path: String, +hash: String, command: String) -> IO(Read):
  match input:
    case None{}: IO.pure(Read, Invalid{"storage", "Invalid saved Solana message"})
    case Some{+stdin}:
      +plan : I.Plan = I.Plan{chain, network, address, id, stdin}
      do IO<Read>:
        identity : String <- digest(Json.utf8(I.text(plan) ++ Bool.pick(String,String.starts_with(stdin,"vault:0x"),hash,"")), command)
        return Loaded{Saved{family, profile, state, plan, path, hash, identity}}

def prepend(value: Result<&1, &1, U32 & String, String>, tail: List<&2, String>) -> List<&2, String>:
  match value:
    case Fail{_}: tail
    case Done{text}: text <> tail

# A NULL or unreadable column makes this record incomplete.
def columns(count: Nat, +stmt: U32, +index: U32) -> IO(List<&2, String>):
  match count:
    case 0n: IO.pure(List<&2, String>, [])
    case 1n+k:
      do IO<List<&2, String>>:
        value : Result<&1, &1, U32 & String, String> <- SQL.stmt.column.text(stmt, index)
        rest : List<&2, String> <- columns(k, stmt, U32.add(index, 1))
        return prepend(value, rest)

def decode(values: List<&2, String>, more: Bool, id: String, +family: String, +command: String) -> IO(Read):
  match values more:
    case _ True{}: IO.pure(Read, Invalid{"usage", "Ambiguous plan profile"})
    case [profile, chain, network, address, path, state, raw, hash] False{}:
      identify(payload(String.eq(family, "solana"), raw), family, profile, state, chain, network, address, id, path, hash, command)
    case _ _: IO.pure(Read, Invalid{"storage", "Incomplete saved plan"})

def fields(found: Bool, +stmt: U32, +command: String, +id: String, +family: String) -> IO(Read):
  match found:
    case False{}: IO.pure(Read, Invalid{"not_found", "No matching public profile for plan " ++ id})
    case True{}:
      do IO<Read>:
        values : List<&2, String> <- columns(8n, stmt, 0)
        more : Bool <- R.sql(Bool, command, SQL.stmt.step(stmt))
        decode(values, more, id, family, command)

def read(+db: U32, +command: String, +id: String, +family: String, tables: String) -> IO(Read):
  do IO<Read>:
    sql : String <- unique(query(family, tables), family, command, id)
    +stmt : U32 <- R.sql(U32, command, SQL.stmt.prepare(db, sql))
    R.bind([id], command, stmt, 1)
    found : Bool <- R.sql(Bool, command, SQL.stmt.step(stmt))
    result : Read <- fields(found, stmt, command, id, family)
    R.sql(Unit, command, SQL.stmt.finalize(stmt))
    return result

def require(result: Read, command: String) -> IO(Saved):
  match result:
    case Loaded{saved}: IO.pure(Saved, saved)
    case Invalid{code, message}: R.fail(Saved, command, code, message)

def load(+db: U32, +command: String, +id: String) -> IO(Saved):
  do IO<Saved>:
    +tables : String <- R.scalar(db, command, "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    family : String <- R.scalar(db, command, families(tables), [id])
    result : Read <- read(db, command, id, family, tables)
    require(result, command)

def nonce_options(packet: Result<&2,&2,String,Policy.Input>, value: String) -> String:
  match packet:
    case Done{Policy.Packet{_,msg}}: ",\"--nonce\"," ++ R.quote(M.address(Token.key(msg,36n))) ++ ",\"--nonce-value\"," ++ R.quote(value)
    case Fail{_}: ""

def options(family: String, +path: String, +hash: String, +payload: String) -> String:
  match family:
    case "bitcoin":
      Bool.pick(String, String.starts_with(path, "m/48'"), ",\"--account\",\"FILE\"", "")
    case "solana":
      Bool.pick(Unit -> String, String.starts_with(payload,"nonce:"), _ => nonce_options(Policy.packet(String.drop(payload,6n)),hash), _ => ",\"--blockhash\"," ++ R.quote(hash))(Unit{}) ++ ",\"--path\"," ++ R.quote(path)
    case "evm":
      Bool.pick(String,String.starts_with(payload,"vault:0x"),",\"--vault\"," ++ R.quote(String.take(hash,42n)) ++ ",\"--asset\"," ++ R.quote(String.take(String.drop(hash,42n),42n)),"") ++ ",\"--path\"," ++ R.quote(path)
    case _: ",\"--path\"," ++ R.quote(path)

def facts(+state: String) -> String:
  +confirmed = String.eq(state, "mined") || String.starts_with(state, "confirmed at ") || String.eq(state, "confirmed") || String.eq(state, "finalized")
  seen = confirmed || String.eq(state, "submitted") || String.eq(state, "accepted") || String.eq(state, "processed") || String.eq(state, "pending") ||
         String.eq(state, "failed") || String.starts_with(state, "failed at ") || String.eq(state, "replaced") || String.eq(state, "conflicted")
  no = String.eq(state, "prepared") || String.eq(state, "abandoned") || String.eq(state, "rejected")
  ",\"state\":" ++ R.quote(state) ++ ",\"submitted\":" ++ Bool.pick(String, seen, "true", Bool.pick(String, no, "false", "null")) ++ ",\"confirmed\":" ++ Bool.pick(String, confirmed, "true", "false")

def object(saved: Saved) -> String:
  Saved{family, profile, state, I.Plan{+chain, +network, address, name, +payload}, path, hash, identity} = saved
  +start = "[\"sigmoid\"," ++ R.quote(chain)
  +args = ",\"--network\"," ++ R.quote(network) ++ options(family, path, hash, payload)
  "{\"identity\":" ++ R.quote(identity) ++ ",\"chain\":" ++ R.quote(chain) ++ ",\"network\":" ++ R.quote(network) ++
  ",\"profile\":" ++ R.quote(profile) ++ ",\"address\":" ++ R.quote(address) ++ ",\"name\":" ++ R.quote(name) ++ facts(state) ++
  ",\"payload\":" ++ R.quote(payload) ++ ",\"signer\":{\"review\":" ++ start ++ ",\"review\"" ++ args ++ "],\"sign\":" ++ start ++ ",\"sign\"" ++ args ++ ",\"--approve\",\"CODE\"]}}"

def export(db: U32, id: String) -> IO(String):
  do IO<String>:
    saved : Saved <- load(db, "plan", id)
    return object(saved)
