import Base
import ./settlement.bend as S
import ./status.bend as B
import ./identity.bend as I
import ./plan.bend as P
import ./vault-plan.bend as Vault
import ./queries.bend as Q
import ./result.bend as R
import ../decoding.bend as D
import ../bitcoin/tx.bend as Tx
import ./replacement.bend as Replacement
import ../bitcoin/psbt.bend as Psbt
import ../evm/intent.bend as Eth
import ../evm/token.bend as Token
import ../evm/grant.bend as Grant
import ../evm/swap.bend as Swap
import ../hype/policy.bend as Spot
import ../sol/policy.bend as Sol
import ../sol/durable.bend as Durable
import ../sol/shape.bend as Shape
import ../sol/address.bend as Address
import ../sol/token.bend as Spl
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def Decision() -> Data:
  S.Decision

def invalid() -> Decision:
  Fail{"Unknown or inconsistent saved payment state"}

def row(attempt: Bool, evidence: S.Evidence, detail: String, txid: String, +options: String) -> Decision:
  +value = S.classify(attempt, evidence)
  actions = Bool.pick(String, S.retry(value), "\"retry\"" ++ Bool.pick(String, String.is_empty(options), "", ","), "") ++ options
  Done{S.Row{value, detail, txid, actions}}

type Tag is Data:
  Prepared{}
  Attempting{}
  Submitted{}
  Processed{}
  Confirmed{}
  Finalized{}
  Failed{}
  Missing{}
  Expired{}
  Ambiguous{}
  Accepted{}
  Rejected{}
  Pending{}
  NonceConflict{}
  Unavailable{}
  Blocked{}
  Stale{}
  Abandoned{}
  Other{}

def tag(+s: String) -> Tag:
  a = Bool.pick(Tag, String.eq(s, "prepared"), Prepared{}, Other{})
  b = Bool.pick(Tag, String.eq(s, "attempting"), Attempting{}, a)
  c = Bool.pick(Tag, String.eq(s, "submitted"), Submitted{}, b)
  d = Bool.pick(Tag, String.eq(s, "processed"), Processed{}, c)
  e = Bool.pick(Tag, String.eq(s, "confirmed"), Confirmed{}, d)
  f = Bool.pick(Tag, String.eq(s, "finalized"), Finalized{}, e)
  g = Bool.pick(Tag, String.eq(s, "failed"), Failed{}, f)
  h = Bool.pick(Tag, String.eq(s, "missing"), Missing{}, g)
  i = Bool.pick(Tag, String.eq(s, "expired"), Expired{}, h)
  j = Bool.pick(Tag, String.eq(s, "ambiguous"), Ambiguous{}, i)
  k = Bool.pick(Tag, String.eq(s, "accepted"), Accepted{}, j)
  l = Bool.pick(Tag, String.eq(s, "rejected"), Rejected{}, k)
  m = Bool.pick(Tag, String.eq(s, "pending"), Pending{}, l)
  n = Bool.pick(Tag, String.eq(s, "nonce conflict"), NonceConflict{}, m)
  o = Bool.pick(Tag, String.eq(s, "abandoned"), Abandoned{}, n)
  Bool.pick(Tag,String.eq(s,"nonce-unavailable"),Unavailable{},Bool.pick(Tag,String.eq(s,"nonce-blocked"),Blocked{},Bool.pick(Tag,String.eq(s,"nonce-stale"),Stale{},o)))

def sol(state: Tag, empty: Bool, id: String) -> Decision:
  match state empty:
    case Prepared{} True{}: row(False{}, S.Solana{S.Checking{}}, "No attempt recorded.", "", "")
    case Attempting{} False{}: row(True{}, S.Solana{S.Checking{}}, "No reply recorded.", id, "")
    case Submitted{} False{}: row(True{}, S.Solana{S.Seen{}}, "The node accepted the payment.", id, "")
    case Processed{} False{}: row(True{}, S.Solana{S.Seen{}}, "The node processed the payment.", id, "")
    case Confirmed{} False{}: row(True{}, S.Solana{S.InBlock{}}, "Confirmed but not final.", id, "")
    case Finalized{} False{}: row(True{}, S.Solana{S.Final{}}, "The network finalized the payment.", id, "")
    case Failed{} False{}: row(True{}, S.Solana{S.Error{}}, "The transaction ran and failed.", id, "")
    case Missing{} False{}: row(True{}, S.Solana{S.LiveMissing{}}, "The node cannot find the payment.", id, "")
    case Stale{} False{}: row(True{}, S.Solana{S.Checking{}}, "The node is behind the saved nonce slot. Check again with a current node.", id, "")
    case Blocked{} False{}: row(True{}, S.Solana{S.Checking{}}, "The nonce account is missing, invalid or no longer controlled by the payer. The reservation remains. Check the account and signature history.", id, "")
    case Unavailable{} False{}: row(True{}, S.Solana{S.Checking{}}, "The nonce is unavailable. This transaction can no longer execute. History may be missing. Check balances or another node before paying again.", id, "")
    case Expired{} False{}: row(True{}, S.Solana{S.TooLate{}}, "The blockhash has expired.", id, "\"new_plan\"")
    case _ _: invalid()

def core(state: Tag) -> Decision:
  match state:
    case Prepared{}: row(False{}, S.HyperCore{S.Ambiguous{}}, "No attempt recorded.", "", "")
    case Ambiguous{}: row(True{}, S.HyperCore{S.Ambiguous{}}, "No clear reply. Check the ledger. Do not send again.", "", "")
    case Accepted{}: row(True{}, S.HyperCore{S.Accepted{}}, "Accepted. No matching ledger entry yet.", "", "")
    case Rejected{}: row(True{}, S.HyperCore{S.Rejected{}}, "The exchange rejected the payment before execution.", "", "")
    case Confirmed{}: row(True{}, S.HyperCore{S.Ledger{}}, "The exchange ledger confirms the payment.", "", "")
    case _: invalid()

def digits(s: String) -> Bool:
  match s:
    case SNil{}: True{}
    case SCon{Chr{+c}, rest}: U32.is_le(48, c) && U32.is_le(c, 57) && digits(rest)

def receipt(parts: List<&2, String>, id: String) -> Decision:
  match parts:
    case [+result, "at", +height, +block]:
      +ok = String.eq(result, "confirmed")
      valid = (ok || String.eq(result, "failed")) && R.public(height, 78n) && digits(height) && Nat.is_eq(String.length(block), 66n) && String.starts_with(block, "0x") && Maybe.is_some(&2, D.Octets, D.hex(String.drop(block, 2n)))
      Bool.pick(Decision, valid, row(True{}, S.Ethereum{S.Receipt{ok}}, Bool.pick(String, ok, "Confirmed in block ", "Execution failed in block ") ++ height ++ " · " ++ block, id, ""), Fail{"Unknown receipt state"})
    case _: invalid()

def evm(state: Tag, empty: Bool, text: String, id: String, options: String, +winner: String) -> Decision:
  match state empty:
    case Prepared{} True{}: row(False{}, S.Ethereum{S.Sending{}}, "No attempt recorded.", "", "")
    case _ True{}: invalid()
    case Prepared{} _: row(True{}, S.Ethereum{S.Sending{}}, "No reply recorded.", id, "")
    case Submitted{} _: row(True{}, S.Ethereum{S.Waiting{}}, "The node accepted the payment.", id, options)
    case Pending{} _: row(True{}, S.Ethereum{S.Waiting{}}, "Waiting for a block.", id, options)
    case Missing{} _: row(True{}, S.Ethereum{S.Absent{}}, "The node cannot find the payment.", id, options)
    case NonceConflict{} _:
      +known = Bool.not(String.is_empty(winner))
      row(True{}, S.Ethereum{S.Conflict{known}}, Bool.pick(String, known, "Replaced by plan " ++ winner, "Another transaction may have used this nonce. The winner is unknown."), id, "")
    case _ _: receipt(String.split(text, ' '), id)


def pending(s: B.State) -> Bool:
  match s:
    case B.Pending{}: True{}
    case B.Detached{True{}}: True{}
    case _: False{}

def describe(state: B.State) -> String:
  match state:
    case B.Mined{n}: "Confirmations: " ++ Nat.show(n)
    case B.Pending{}: "Waiting for a block."
    case B.Detached{pool}: Bool.pick(String, pool, "The block changed. The payment is pending again.", "The block changed. The node cannot find the payment.")
    case B.Replaced{by}: "Replaced by transaction " ++ by
    case B.Conflicted{by}: "A different transaction spent the inputs: " ++ by
    case B.Missing{}: "The node has not reported this payment."

def options(tx: Maybe<&2, Tx.Tx>, saved: String, bump: Bool, child: Bool) -> String:
  match tx:
    case None{}: ""
    case Some{Tx.Tx{_, ins, +outs, _}}:
      count = Nat.sub(List.length(&2, Tx.TxOut, outs), 1n)
      +change = String.eq(D.hex_encode(Tx.outs(List.take(&2, Tx.TxOut, outs, count))), saved)
      +replace = change && bump && Replacement.signals(ins)
      Bool.pick(String, replace, "\"bump\"", "") ++ Bool.pick(String, change && child, Bool.pick(String, replace, ",", "") ++ "\"child_fee\"", "")

def checked(bytes: Maybe<&2, D.Octets>, saved: String, bump: String, child: String) -> String:
  match bytes:
    case Some{raw}: options(Tx.parse(raw), saved, String.eq(bump, "1"), String.eq(child, "1"))
    case None{}: ""

def fees(parts: List<&2, String>) -> String:
  match parts:
    case [bump, child, saved, raw]: checked(D.hex(raw), saved, bump, child)
    case _: ""

def tracked_depth(m: Maybe<&2, Nat>, +accepted: Bool, rival: String, confirmed: String, prior: String, pool: String, id: String, options: String) -> Decision:
  match m:
    case None{}: Fail{"Invalid confirmation count"}
    case Some{n}:
      +seen : B.State = B.classify(n, rival, String.eq(confirmed, "1"), String.eq(prior, "1"), String.eq(pool, "1"))
      actions = Bool.pick(Unit -> String, accepted && pending(seen), _ => fees(String.split(options, ':')), _ => "")(Unit{})
      row(True{}, S.Bitcoin{seen, accepted}, describe(seen), id, actions)

def tracked_btc(parts: List<&2, String>, +state: String, id: String, options: String) -> Decision:
  match parts:
    case [depth, rival, confirmed, prior, pool]:
      +accepted = String.eq(state, "submitted")
      Bool.pick(Decision, accepted || String.eq(state, "attempting"), tracked_depth(Nat.read(depth), accepted, rival, confirmed, prior, pool, id, options), Fail{"Unknown Bitcoin state"})
    case _: invalid()


def btc(state: Tag, empty: Bool, tracked: List<&2, String>, text: String, id: String, options: String) -> Decision:
  match state empty tracked:
    case Prepared{} True{} _: row(False{}, S.Bitcoin{B.Missing{}, False{}}, "No attempt recorded.", "", "")
    case Abandoned{} True{} _: row(False{}, S.Bitcoin{B.Missing{}, False{}}, "This plan was abandoned.", "", "")
    case _ False{} parts: tracked_btc(parts, text, id, options)
    case _ _ _: invalid()

def describe_evm(note: String, result: Decision) -> Decision:
  match result:
    case Fail{why}: Fail{why}
    case Done{S.Row{outcome,detail,hash,actions}}: Done{S.Row{outcome,detail ++ note,hash,actions}}

def lookup(family: String, +state: String, +txid: String, kind: String, info: String, +options: String) -> Decision:
  match family:
    case "evm": describe_evm(options,evm(tag(state), String.is_empty(txid), state, txid, Bool.pick(String, String.eq(kind, "original"), "\"speed_up\",\"cancel\"", ""), info))
    case "solana": sol(tag(state), String.is_empty(txid), txid)
    case "hypercore": core(tag(state))
    case _: btc(tag(state), String.is_empty(txid), String.split(info, ':'), state, txid, options)

def bitcoin(+t: String) -> String:
  +tracking = P.has(t, "tracked") && P.has(t, "submissions")
  +links = P.has(t, "replacements")
  inputs = P.has(t, "submissions") && P.has(t, "reservations") && P.has(t, "settled")
  bumps = Bool.pick(String, links, "SELECT parent,child,'bump' FROM replacements", "SELECT '','','' WHERE 0")
  children = Bool.pick(String, inputs,
    " UNION SELECT s.plan,p.id,'child fee' FROM (SELECT plan,network,txid FROM reservations UNION ALL SELECT plan,network,txid FROM settled) i " ++
    "JOIN submissions s ON s.txid=i.txid JOIN plans parent ON parent.id=s.plan AND parent.network=i.network JOIN plans p ON p.id=i.plan WHERE p.recipients=''", "")
  +child = P.has(t, "ledger") && P.has(t, "activity") && P.has(t, "descriptors") && P.has(t, "reservations") && P.has(t, "submissions")
  eligible = Bool.pick(String, child, "b.recipients<>'' AND EXISTS(SELECT 1 FROM ledger l JOIN activity a ON a.address=l.address JOIN descriptors d ON d.change=a.desc AND d.name=l.name WHERE l.name=b.name AND l.txid=s.txid AND l.status='pending' AND NOT EXISTS(SELECT 1 FROM reservations r WHERE r.txid=l.txid AND r.vout=l.vout AND r.network=b.network)" ++ Bool.pick(String, P.has(t, "frozen"), " AND NOT EXISTS(SELECT 1 FROM frozen f WHERE f.name=l.name AND f.point=l.txid||':'||l.vout)", "") ++ ")", "0")
  replace = Bool.pick(String, links, "NOT EXISTS(SELECT 1 FROM replacements r JOIN plans p ON p.id=r.child WHERE r.parent=b.id AND p.state<>'abandoned')", "1")
  ",edges(parent,child,kind) AS MATERIALIZED (" ++ bumps ++ children ++ "),pairs(target,member) AS (" ++
  "SELECT id,id FROM targets UNION SELECT parent,child FROM edges UNION SELECT child,parent FROM edges) " ++
  "SELECT x.id,x.at,b.id,b.state," ++ Bool.pick(String, P.has(t, "submissions"), "CASE WHEN s.plan IS NULL THEN '' ELSE nullif(s.txid,'') END", "''") ++
  ",coalesce((SELECT kind FROM edges WHERE child=b.id),'original')," ++
  Bool.pick(String, tracking, "CASE WHEN t.txid IS NULL THEN '0::0:0:'||(b.state='submitted') ELSE depth||':'||coalesce(rival,'')||':'||coalesce(confirmed,0)||':'||prior||':'||pool END", "'0::0:0:'||(b.state='submitted')") ++
  Bool.pick(String, P.has(t, "checked"), ",CASE WHEN b.id=x.id AND b.state='submitted' THEN (" ++ replace ++ ")||':'||(" ++ eligible ++ ")||':'||b.recipients||':'||coalesce((SELECT raw FROM checked WHERE plan=b.id),'') ELSE '' END", ",''") ++
  " FROM targets x JOIN pairs ON target=x.id JOIN plans b ON b.id=member AND b.name=(SELECT name FROM plans WHERE id=x.id)" ++
  Bool.pick(String, P.has(t, "submissions"), " LEFT JOIN submissions s ON s.plan=b.id", "") ++ Bool.pick(String, tracking, " LEFT JOIN tracked t ON t.name=b.name AND t.txid=s.txid", "")

def query(family: String, +t: String, +modern: Bool) -> String:
  match family:
    case "bitcoin": bitcoin(t)
    case "hypercore": " SELECT x.id,x.at,h.id,h.state,'','','','' FROM targets x JOIN hyper_plans h USING(id)"
    case "solana":
      Bool.pick(String, P.has(t, "sol_attempts"),
        " SELECT id,at,id,CASE WHEN plan IS NULL THEN 'prepared' ELSE coalesce(state,'attempting') END,CASE WHEN plan IS NULL THEN '' ELSE nullif(signature,'') END,'','','' FROM targets LEFT JOIN sol_attempts ON plan=id",
        " SELECT id,at,id,'prepared','','','','' FROM targets")
    case _:
      +attempts = P.has(t, "evm_attempts")
      Bool.pick(String, modern, ",winners AS (SELECT name,original,id,min(rowid) FROM evm_plans WHERE state GLOB 'confirmed at *' OR state GLOB 'failed at *' GROUP BY name,original)", "") ++
      " SELECT x.id,x.at,e.id,e.state," ++ Bool.pick(String, attempts, "CASE WHEN a.plan IS NULL THEN '' ELSE nullif(a.txid,'') END", "''") ++ "," ++
      Bool.pick(String, modern, "e.kind,coalesce(w.id,'')", "'',''") ++
      Bool.pick(String,P.has(t,"approval_plans"),", CASE WHEN e.raw GLOB 'approve:*' THEN ' Allowance change.'||coalesce((SELECT ' Allowance '||verdict||': requested '||target||', observed '||observed||' at '||block FROM approval_plans WHERE plan=e.id AND (e.state GLOB 'confirmed at *' OR e.state GLOB 'failed at *')),'') ELSE '' END",", ''") ++
      Bool.pick(String,attempts && P.has(t,"swap_receipts"),"||coalesce((SELECT detail FROM swap_receipts r WHERE r.plan=e.id AND r.txid=a.txid AND r.state=e.state),'')","") ++
      Bool.pick(String,attempts && P.has(t,"base_receipts"),"||coalesce((SELECT detail FROM base_receipts r WHERE r.plan=e.id AND r.txid=a.txid AND r.state=e.state),'')","") ++ " FROM targets x " ++
      Bool.pick(String, modern, "JOIN evm_plans p ON p.id=x.id JOIN evm_plans e ON e.name=p.name AND e.original IS p.original LEFT JOIN winners w ON w.name=e.name AND w.original=e.original", "JOIN evm_plans e ON e.id=x.id") ++
      Bool.pick(String, attempts, " LEFT JOIN evm_attempts a ON a.plan=e.id", "") ++ " ORDER BY x.id,e.rowid"

def column(stmt: U32, i: U32, cmd: String) -> IO(String):
  R.sql(String, cmd, SQL.stmt.column.text(stmt, i))

def related(xs: List<&2, S.Related>, sep: String) -> String:
  match xs:
    case Nil{}: ""
    case Con{S.Related{name, kind, outcome}, rest}:
      sep ++ "{\"name\":" ++ R.quote(name) ++ ",\"kind\":" ++ R.quote(kind) ++ ",\"outcome\":" ++ R.quote(S.name(outcome)) ++ "}" ++ related(rest, ",")

def member(values: List<&2, String>, family: String, +name: String, id: String, acc: S.Group) -> S.Group:
  match values:
    case [state, hash, +kind, info, options]:
      S.add(lookup(family, state, hash, kind, info, options), String.eq(name, id), name, kind, acc)
    case _: S.add(invalid(), String.eq(name, id), name, "", acc)

def body(group: S.Group) -> Result<&2, &2, String, String>:
  match group:
    case S.Group{Fail{error}, _}: Fail{error}
    case S.Group{Done{S.Row{outcome, detail, txid, actions}}, others}:
      Done{R.quote(S.name(outcome)) ++ ",\"detail\":" ++ R.quote(detail) ++ ",\"txid\":" ++ R.quote(txid) ++ ",\"actions\":[" ++ actions ++ "],\"related\":[" ++ related(others, "") ++ "]}"}

def rows(+count: Nat, +stmt: U32, +cmd: String, +family: String, +id: String, acc: S.Group) -> IO(Result<&2, &2, String, String>):
  match count:
    case 0n: IO.pure(Result<&2, &2, String, String>, body(acc))
    case 1n+rest:
      do IO<Result<&2, &2, String, String>>:
        name : String <- column(stmt, 2, cmd)
        values : List<&2, String> <- P.columns(5n, stmt, 3)
        next : S.Group = member(values, family, name, id, acc)
        _ : Bool <- Bool.pick(Unit -> IO(Bool), Nat.is_eq(rest, 0n), _ => IO.pure(Bool, False{}), _ => R.sql(Bool, cmd, SQL.stmt.step(stmt)))(Unit{})
        rows(rest, stmt, cmd, family, id, next)

def group(+family: String, +table: String, +tables: String, modern: Bool, all: Bool) -> String:
  scope = Bool.pick(String, all, Bool.pick(String, String.eq(family, "hypercore"),
    " JOIN profiles USING(network) WHERE name=?1 AND chain='hype' AND lower(address)=sender", " WHERE name=?1"), " WHERE id=?1")
  "SELECT *,'" ++ family ++ "',CAST(count(*) OVER (PARTITION BY id) AS TEXT) FROM (WITH targets(id,at) AS (SELECT id,json_quote(CAST(refreshed_at AS TEXT)) FROM " ++ Q.saved(table) ++ scope ++ ")" ++
    query(family, tables, modern) ++ ") AS members"

def allowance(saved: P.Read, db: U32, command: String, id: String) -> IO(String):
  match saved:
    case P.Loaded{P.Saved{"evm",_,_,I.Plan{_,_,_,_,text},_,_,_}}:
      Bool.pick(Unit -> IO(String),String.starts_with(text,"approve:0x"),_ => R.scalar(db,command,
        "SELECT ',\"allowance\":'||json_object('asset',asset,'spender',spender,'prior',prior,'target',target," ++
        "'status',CASE WHEN mined THEN verdict END,'observed',CASE WHEN mined THEN observed END,'block',CASE WHEN mined THEN block END) " ++
        "FROM approval_plans JOIN (SELECT id,(state GLOB 'confirmed at *' OR state GLOB 'failed at *') AS mined FROM evm_plans) ON plan=id WHERE plan=?",[id]),_ => IO.pure(String,""))(Unit{})
    case _: IO.pure(String,"")

def report(saved: P.Saved, at: String, value: String, extra: String) -> String:
  P.Saved{_, profile, _, I.Plan{chain, network, _, name, _}, _, _, identity} = saved
  "{\"identity\":" ++ R.quote(identity) ++ ",\"name\":" ++ R.quote(name) ++ ",\"profile\":" ++ R.quote(profile) ++ ",\"chain\":" ++ R.quote(chain) ++ ",\"network\":" ++ R.quote(network) ++ ",\"checked_at\":" ++ at ++ extra ++ ",\"outcome\":" ++ value

def parsed(-A: Data, result: Result<&2, &2, String, A>) -> Bool:
  match result:
    case Done{_}: True{}
    case Fail{_}: False{}

def transaction(raw: Maybe<&2, D.Octets>, grant: Bool, token: Bool, network: Maybe<&2, Eth.Network>) -> Bool:
  match raw grant token network:
    case Some{bytes} True{} _ Some{net}: parsed(Token.Payment, Grant.prepare(bytes, net))
    case Some{bytes} False{} True{} Some{net}: parsed(Token.Payment, Token.prepare(bytes, net))
    case Some{bytes} False{} False{} Some{net}: parsed(Eth.Plan, Eth.prepare(bytes, net))
    case _ _ _ _: False{}

def nonce(packet: Result<&2,&2,String,Sol.Input>, payer: Maybe<&2,D.Octets>) -> Bool:
  match packet payer:
    case Done{Sol.Packet{token,+msg}} Some{key}:
      accounts = Bool.pick(Sol.Accounts,token,Sol.Spl{Spl.key(msg,68n),Spl.key(msg,100n)},Sol.Sol{})
      parsed(Durable.Approved,Durable.decide(accounts,"",key,Spl.key(msg,36n),Shape.block(msg),msg))
    case _ _: False{}

def solana(packet: Result<&2, &2, String, Sol.Input>, payer: Maybe<&2, D.Octets>) -> Bool:
  match packet payer:
    case Done{Sol.Packet{token, +msg}} Some{key}:
      accounts = Bool.pick(Sol.Accounts, token, Sol.Spl{Spl.key(msg, 36n), Spl.key(msg, 68n)}, Sol.Sol{})
      parsed(Sol.Accepted, Sol.decide(accounts, "", msg, key))
    case _ _: False{}

# Reading a status checks the request format, not the full signing policy.
def readable(family: String, plan: I.Plan, meta: String) -> Bool:
  match family:
    case "bitcoin":
      I.Plan{_, _, _, _, text} = plan
      Maybe.is_some(&2, Psbt.Psbt, Psbt.parse.base64(text))
    case "solana":
      I.Plan{_, _, +payer, _, +text} = plan
      Bool.pick(Unit -> Bool, String.starts_with(text,"nonce:"), _ => nonce(Sol.packet(String.drop(text,6n)),Address.decode(payer)), _ => solana(Sol.packet(text), Address.decode(payer)))(Unit{})
    case "hypercore":
      I.Plan{_, network, signer, _, text} = plan
      parsed(Spot.Accepted, Spot.decide(String.eq(network, "mainnet"), signer, text))
    case "evm":
      I.Plan{+chain, +network, +signer, _, +text} = plan
      +token = String.starts_with(text, "erc20:0x")
      +grant = String.starts_with(text,"approve:0x")
      ok = (grant || token || String.starts_with(text, "0x")) && Nat.is_le(String.length(text), Bool.pick(Nat, grant, 392n, Bool.pick(Nat, token, 390n, 354n)))
      offset = Bool.pick(Nat,grant,10n,Bool.pick(Nat,token,8n,2n))
      Bool.pick(Unit -> Bool, String.starts_with(text,"vault:0x"),
        _ => Maybe.is_some(&2,Vault.Saved,Vault.saved(chain ++ ":" ++ network,signer,text,meta)),
        _ => Bool.pick(Unit -> Bool, String.starts_with(text,"swap:0x"),
        _ => Maybe.is_some(&2,Swap.Swap,Swap.saved(chain ++ ":" ++ network,signer,text)),
        _ => Bool.pick(Unit -> Bool, ok, _ => transaction(D.hex(String.drop(text,offset)), grant, token, Eth.lookup(chain ++ ":" ++ network)), _ => False{})(Unit{}))(Unit{}))(Unit{})
    case _: False{}

def failed(name: String) -> String:
  "{\"name\":" ++ R.quote(name) ++ ",\"error\":\"Cannot read this payment.\"}"

def listed(result: P.Read, value: Result<&2, &2, String, String>, id: String, at: String, extra: String) -> String:
  match result value:
    case P.Loaded{P.Saved{+family, profile, state, +plan, path, +hash, identity}} Done{text}:
      saved : P.Saved = P.Saved{family, profile, state, plan, path, hash, identity}
      Bool.pick(Unit -> String, readable(family, plan, hash), _ => report(saved, at, text, extra), _ => failed(id))(Unit{})
    case _ _: failed(id)

def size(value: Maybe<&2, Nat>, cmd: String) -> IO(Nat):
  match value:
    case Some{n}: IO.pure(Nat, n)
    case None{}: R.fail(Nat, cmd, "storage", "Invalid payment count")

def read_group(+stmt: U32, +cmd: String, family: String, id: String) -> IO(Result<&2, &2, String, String>):
  do IO<Result<&2, &2, String, String>>:
    total : String <- column(stmt, 9, cmd)
    n : Nat <- size(Nat.read(total), cmd)
    rows(n, stmt, cmd, family, id, S.Group{invalid(), []})

def collect(fuel: Nat, found: Bool, +db: U32, +stmt: U32, +tables: String, names: String, reports: String, +sep: String) -> IO(String):
  match fuel found:
    case _ False{}: IO.pure(String, "{\"plans\":[" ++ names ++ "],\"rows\":[" ++ reports ++ "]}")
    case 0n True{}: R.fail(String, "payments", "storage", "Invalid payment count")
    case 1n+k True{}:
      do IO<String>:
        +id : String <- column(stmt, 0, "payments")
        at : String <- column(stmt, 1, "payments")
        +family : String <- column(stmt, 8, "payments")
        value : Result<&2, &2, String, String> <- read_group(stmt, "payments", family, id)
        more : Bool <- R.sql(Bool, "payments", SQL.stmt.step(stmt))
        match_name : String <- R.scalar(db, "payments", P.families(tables), [id])
        +result : P.Read <- Bool.pick(Unit -> IO(P.Read), String.eq(match_name, family), _ => P.read(db, "payments", id, family, tables), _ => IO.pure(P.Read, P.Invalid{"usage", "Ambiguous plan name"}))(Unit{})
        extra : String <- allowance(result,db,"payments",id)
        item : String = listed(result, value, id, at, extra)
        collect(k, more, db, stmt, tables, R.quote(id) ++ sep ++ names, item ++ sep ++ reports, ",")

def include(+tables: String, +table: String, family: String, modern: Bool) -> String:
  Bool.pick(Unit -> String, P.has(tables, table), _ => " UNION ALL " ++ group(family, table, tables, modern, True{}), _ => "")(Unit{})

def count(found: Bool, stmt: U32) -> IO(Nat):
  match found:
    case False{}: IO.pure(Nat, 0n)
    case True{}:
      do IO<Nat>:
        total : String <- column(stmt, 10, "payments")
        size(Nat.read(total), "payments")

def payments(+db: U32, +account: String) -> IO(String):
  do IO<String>:
    _ : String <- R.scalar(db, "payments", "SELECT name FROM profiles WHERE name=?", [account])
    +t : String <- R.scalar(db, "payments", "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    modern : String <- R.scalar(db, "payments", "SELECT CAST(count(*) AS TEXT) FROM pragma_table_info('evm_plans') WHERE name='kind'", [])
    sql : String = "SELECT *,CAST(count(*) OVER () AS TEXT) FROM (SELECT '' AS id,'','','','','','','','','' WHERE 0 AND ?1 IS NULL" ++
      include(t, "plans", "bitcoin", False{}) ++ include(t, "evm_plans", "evm", String.eq(modern, "1")) ++
      include(t, "sol_plans", "solana", False{}) ++ include(t, "hyper_plans", "hypercore", False{}) ++ ") ORDER BY 1 DESC,9"
    +stmt : U32 <- R.sql(U32, "payments", SQL.stmt.prepare(db, sql))
    R.bind([account], "payments", stmt, 1)
    +found : Bool <- R.sql(Bool, "payments", SQL.stmt.step(stmt))
    n : Nat <- count(found, stmt)
    text : String <- collect(n, found, db, stmt, t, "", "", "")
    R.sql(Unit, "payments", SQL.stmt.finalize(stmt))
    return text

def single(value: Result<&2, &2, String, String>, saved: P.Saved, at: String, extra: String) -> IO(String):
  match value:
    case Done{text}: IO.pure(String, report(saved, at, text, extra))
    case Fail{error}: R.fail(String, "outcome", "storage", error)

def table(family: String) -> String:
  match family:
    case "bitcoin": "plans"
    case "solana": "sol_plans"
    case "hypercore": "hyper_plans"
    case _: "evm_plans"

def outcome(+db: U32, +id: String, +saved: P.Saved) -> IO(String):
  P.Saved{+family, _, _, _, _, _, _} = saved
  do IO<String>:
    t : String <- R.scalar(db, "outcome", "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    modern : String <- R.scalar(db, "outcome", "SELECT CAST(count(*) AS TEXT) FROM pragma_table_info('evm_plans') WHERE name='kind'", [])
    +stmt : U32 <- R.sql(U32, "outcome", SQL.stmt.prepare(db, group(family, table(family), t, String.eq(modern, "1"), False{})))
    R.bind([id], "outcome", stmt, 1)
    found : Bool <- R.sql(Bool, "outcome", SQL.stmt.step(stmt))
    R.require(found, "outcome", "storage", "Missing payment")
    at : String <- column(stmt, 1, "outcome")
    value : Result<&2, &2, String, String> <- read_group(stmt, "outcome", family, id)
    R.sql(Unit, "outcome", SQL.stmt.finalize(stmt))
    extra : String <- allowance(P.Loaded{saved},db,"outcome",id)
    single(value, saved, at, extra)

def run(+db: U32, +id: String) -> IO(String):
  do IO<String>:
    saved : P.Saved <- P.load(db, "outcome", id)
    outcome(db, id, saved)
