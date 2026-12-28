import Base
import ./preview-binding.bend as P
import ./plan.bend as Plan
import ./result.bend as R
import ./queries.bend as Q
import ./identity.bend as I
import ../sol/policy.bend as S
import ../sol/token.bend as T
import ../sol/message.bend as M
import ../sol/shape.bend as H

def observation(o: P.Observation) -> String:
  match o:
    case P.Unknown{}: "unknown"
    case P.Same{}: "same"
    case P.Changed{}: "changed"
    case P.Fresh{}: "fresh"
    case P.Stale{}: "stale"

def fields(result: P.Binding) -> String:
  match result:
    case P.Absent{}: "\"binding\":\"none\",\"report\":null,\"at\":null,\"observation\":\"none\""
    case P.Mismatch{}: "\"binding\":\"mismatch\",\"report\":null,\"at\":null,\"observation\":\"none\""
    case P.Current{report, at, o}:
      "\"binding\":\"current\",\"report\":" ++ report ++ ",\"at\":" ++ R.quote(at) ++ ",\"observation\":" ++ R.quote(observation(o))

def hash(+value: String) -> String:
  "length(" ++ value ++ ")=66 AND substr(" ++ value ++ ",1,2)='0x' AND substr(" ++ value ++ ",3) NOT GLOB '*[^0-9a-fA-F]*'"

def decimal(+field: String) -> String:
  "typeof(" ++ field ++ ")='text' AND length(" ++ field ++ ") BETWEEN 1 AND 78 AND " ++ field ++ " NOT GLOB '*[^0-9]*'"

def rows(+key: String, checks: String) -> String:
  " AND json_type(r,'$." ++ key ++ "')='array' AND NOT EXISTS(SELECT 1 FROM json_each(r,'$." ++ key ++ "') item WHERE CASE WHEN type='object' THEN (" ++
  "json_type(value,'$.account')='text' AND length(value->>'account')>0 AND (SELECT count(*) FROM json_each(item.value,'$.asset'))=3 AND " ++
  "((value->>'$.asset.kind'='native' AND value->'$.asset.id'='null') OR (value->>'$.asset.kind'='token' AND json_type(value,'$.asset.id')='text' AND length(value->>'$.asset.id')>0)) AND " ++
  "(value->'$.asset.decimals'='null' OR (json_type(value,'$.asset.decimals')='integer' AND value->>'$.asset.decimals' BETWEEN 0 AND 255)) AND " ++ checks ++ ") IS NOT TRUE ELSE 1 END)"

# Version 1 emits only printable ASCII without escapes. Reject duplicate keys and extra fields.
def valid(evm: Bool, base: Bool) -> String:
  fee = Bool.pick(String,base,
    "(SELECT count(*) FROM json_each(r,'$.fee'))=6 AND r->>'$.fee.block'=?2 AND " ++ hash("(r->>'$.fee.block')") ++
    " AND " ++ decimal("(r->>'$.fee.executionMaxWei')") ++ " AND " ++ decimal("(r->>'$.fee.dataEstimateWei')") ++
    " AND " ++ decimal("(r->>'$.fee.operatorEstimateWei')") ++ " AND " ++ decimal("(r->>'$.fee.totalEstimateWei')") ++
    " AND " ++ decimal("(r->>'$.fee.balanceMarginWei')"),
    "(SELECT count(*) FROM json_each(r,'$.fee'))=1 AND " ++ decimal("(r->>'$.fee.max')"))
  point = Bool.pick(String, evm, "r->>'$.point.kind'='block' AND " ++ hash("(r->>'$.point.id')"), "r->>'$.point.kind'='slot' AND r->'$.point.id'=r->'$.point.height'")
  String.join([
    "WITH data(r) AS (SELECT CASE WHEN typeof(report)='text' AND typeof(at)='integer' AND at>=0 AND typeof(identity)='text'",
    "AND length(CAST(identity AS BLOB))=64 AND identity NOT GLOB '*[^0-9a-f]*' AND length(CAST(report AS BLOB))<=8192 THEN report END FROM previews WHERE plan=?)",
    "SELECT CASE WHEN json_valid(r) AND length(r)=length(CAST(r AS BLOB)) AND r NOT GLOB '*[^ -~]*' AND instr(r,char(92))=0 THEN CASE WHEN",
    "NOT EXISTS(SELECT 1 FROM json_tree(r) GROUP BY parent,key HAVING count(*)>1) AND (SELECT count(*) FROM json_each(r))=8",
    "AND r->'version'='1' AND json_type(r,'$.plan')='text' AND", fee,
    "AND (r->'point'='null' OR ((SELECT count(*) FROM json_each(r,'$.point'))=3 AND", decimal("(r->>'$.point.height')"), "AND", point, "))",
    "AND ((r->>'status' IN ('failed','unavailable') AND json_type(r,'$.reason')='text' AND length(r->>'reason')>0",
    "AND json_array_length(r,'$.changes')=0 AND json_array_length(r,'$.missing')=0) OR",
    "(r->'reason'='null' AND json_type(r,'$.point')='object' AND json_array_length(r,'$.changes')+json_array_length(r,'$.missing') BETWEEN 1 AND 3",
    "AND r->>'status'=CASE WHEN json_array_length(r,'$.missing')>0 THEN 'partial' ELSE 'complete' END))",
    rows("changes", "(SELECT count(*) FROM json_each(item.value))=6 AND value->>'role' IN ('sender','recipient') AND " ++ decimal("(value->>'before')") ++ " AND " ++ decimal("(value->>'after')") ++ " AND json_type(value,'$.delta')='text' AND " ++ decimal("substr(value->>'delta',1+(substr(value->>'delta',1,1)='-'))")),
    rows("missing", "(SELECT count(*) FROM json_each(item.value))=3 AND json_type(value,'$.reason')='text' AND length(value->>'reason')>0"),
    "THEN r ELSE '' END ELSE '' END FROM data"], " ")

def checked(report: String, +db: U32, +id: String, identity: String, +tip: String, evm: Bool) -> IO(P.Binding):
  match report:
    case "": IO.pure(P.Binding, P.Mismatch{})
    case +text:
      do IO<P.Binding>:
        stored : String <- R.scalar(db, "preview", "SELECT identity FROM previews WHERE plan=?", [id])
        at : String <- R.scalar(db, "preview", "SELECT CAST(at AS TEXT) FROM previews WHERE plan=?", [id])
        name : String <- R.scalar(db, "preview", "SELECT ?->>'plan'", [text])
        +point : String <- R.scalar(db, "preview", "SELECT coalesce(?->>'$.point.id','')", [text])
        o : P.Observation = Bool.pick(Unit -> P.Observation, evm, _ => P.observe(point, tip), _ => P.slots(P.slot(tip), P.slot(point)))(Unit{})
        return P.bind(stored, identity, name, id, text, at, o)

def lookup(found: Bool, +db: U32, +id: String, identity: String, +tip: String, +evm: Bool, +base: Bool) -> IO(P.Binding):
  match found:
    case False{}: IO.pure(P.Binding, P.Absent{})
    case True{}:
      do IO<P.Binding>:
        text : String <- R.scalar(db, "preview", valid(evm,base), Bool.pick(List<&2,String>,base,[id,tip],[id]))
        checked(text, db, id, identity, tip, evm)

def sol_tip(packet: Result<&2, &2, String, S.Input>, tokens: Bool, db: U32, profile: String, network: String, native: String) -> IO(String):
  match packet tokens:
    case Done{S.Packet{False{}, _}} _: IO.pure(String, native)
    case Done{S.Packet{True{}, +msg}} True{}:
      source = M.address(T.key(msg, 36n))
      do IO<String>:
        token : String <- R.scalar(db, "preview", "SELECT coalesce((SELECT slot FROM " ++ Q.saved("spl") ++ " WHERE name=? AND network=? AND account=? AND mint=?),'')", [profile,network,source,M.address(H.mint(msg))])
        return P.oldest(P.slot(native), P.slot(token))
    case _ _: IO.pure(String, "")

def synced_tip(family: String, +tables: String, +db: U32, +profile: String, plan: I.Plan) -> IO(String):
  match family:
    case "evm":
      Bool.pick(Unit -> IO(String), Plan.has(tables,"evm_accounts"), _ => R.scalar(db, "preview", "SELECT coalesce((SELECT tip FROM evm_accounts WHERE name=? AND typeof(tip)='text' AND length(CAST(tip AS BLOB))=66 AND " ++ hash("tip") ++ "),'')", [profile]), _ => IO.pure(String,""))(Unit{})
    case "solana":
      I.Plan{_, network, _, _, payload} = plan
      do IO<String>:
        native : String <- Bool.pick(Unit -> IO(String), Plan.has(tables,"sol_accounts"), _ => R.scalar(db, "preview", "SELECT coalesce((SELECT slot FROM " ++ Q.saved("sol_accounts") ++ " WHERE name=?),'')", [profile]), _ => IO.pure(String,""))(Unit{})
        sol_tip(S.packet(payload), Plan.has(tables,"spl"), db, profile, network, native)
    case _: IO.pure(String,"")

def read(saved: Plan.Saved, +db: U32, +id: String) -> IO(String):
  Plan.Saved{+family, profile, _, +plan, _, _, +identity} = saved
  I.Plan{chain,_,_,_,text} = plan
  +base = String.eq(chain,"base")
  +evm = String.eq(family, "evm")
  do IO<String>:
    R.require(base || Bool.not(evm && String.starts_with(text,"approve:")), "preview", "unsupported", "Balance previews are unavailable for allowance changes")
    +tables : String <- R.scalar(db, "preview", "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    +tip : String <- synced_tip(family, tables, db, profile, plan)
    found : Bool <- Bool.pick(Unit -> IO(Bool), evm || String.eq(family,"solana"), _ => R.present(~(h => c => s => a => R.scalar(h,c,s,a)), db, "preview", "previews", "plan=?", [id]), _ => IO.pure(Bool,False{}))(Unit{})
    binding : P.Binding <- lookup(found, db, id, identity, tip, evm, base)
    synced : String = Bool.pick(String, String.is_empty(tip), "null", "{\"id\":" ++ R.quote(tip) ++ "}")
    return "{\"identity\":" ++ R.quote(identity) ++ ",\"synced\":" ++ synced ++ "," ++ fields(binding) ++ "}"

def run(+db: U32, +id: String) -> IO(String):
  do IO<String>:
    saved : Plan.Saved <- Plan.load(db,"preview",id)
    read(saved, db, id)
