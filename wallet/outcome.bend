import Base
import ./settlement.bend as S
import ./status.bend as B
import ./identity.bend as I
import ./plan.bend as P
import ./queries.bend as Q
import ./result.bend as R
import ../decoding.bend as D
import ../bitcoin/tx.bend as Tx
import ./replacement.bend as Replacement
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

type ResultRow is Data:
  Row{outcome: S.Outcome, detail: String, txid: String, actions: String}

def invalid() -> IO(ResultRow):
  R.fail(ResultRow, "outcome", "storage", "Unknown or inconsistent saved payment state")

def row(attempt: Bool, evidence: S.Evidence, detail: String, txid: String, +options: String) -> IO(ResultRow):
  +value = S.classify(attempt, evidence)
  actions = Bool.pick(String, S.retry(value), "\"retry\"" ++ Bool.pick(String, String.is_empty(options), "", ","), "") ++ options
  IO.pure(ResultRow, Row{value, detail, txid, actions})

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
  o

def sol(state: Tag, empty: Bool, id: String) -> IO(ResultRow):
  match state empty:
    case Prepared{} True{}: row(False{}, S.Solana{S.Checking{}}, "No attempt recorded.", "", "")
    case Attempting{} False{}: row(True{}, S.Solana{S.Checking{}}, "No reply recorded.", id, "")
    case Submitted{} False{}: row(True{}, S.Solana{S.Seen{}}, "The node accepted the payment.", id, "")
    case Processed{} False{}: row(True{}, S.Solana{S.Seen{}}, "The node processed the payment.", id, "")
    case Confirmed{} False{}: row(True{}, S.Solana{S.InBlock{}}, "Confirmed but not final.", id, "")
    case Finalized{} False{}: row(True{}, S.Solana{S.Final{}}, "The network finalized the payment.", id, "")
    case Failed{} False{}: row(True{}, S.Solana{S.Error{}}, "The transaction ran and failed.", id, "")
    case Missing{} False{}: row(True{}, S.Solana{S.LiveMissing{}}, "The node cannot find the payment.", id, "")
    case Expired{} False{}: row(True{}, S.Solana{S.TooLate{}}, "The blockhash has expired.", id, "\"new_plan\"")
    case _ _: invalid()

def core(state: Tag) -> IO(ResultRow):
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

def receipt(parts: List<&2, String>, id: String) -> IO(ResultRow):
  match parts:
    case [+result, "at", +height, +block]:
      +ok = String.eq(result, "confirmed")
      do IO<ResultRow>:
        R.require((ok || String.eq(result, "failed")) && R.public(height, 78n) && digits(height) && Nat.is_eq(String.length(block), 66n) && String.starts_with(block, "0x") && Maybe.is_some(&2, D.Octets, D.hex(String.drop(block, 2n))), "outcome", "storage", "Unknown receipt state")
        row(True{}, S.Ethereum{S.Receipt{ok}}, Bool.pick(String, ok, "Confirmed in block ", "Execution failed in block ") ++ height ++ " · " ++ block, id, "")
    case _: invalid()

def evm(state: Tag, empty: Bool, text: String, id: String, options: String, +winner: String) -> IO(ResultRow):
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


def depth_value(m: Maybe<&2, Nat>) -> IO(Nat):
  match m:
    case Some{n}: IO.pure(Nat, n)
    case _: R.fail(Nat, "outcome", "storage", "Invalid confirmation count")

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

def tracked_btc(parts: List<&2, String>, +state: String, id: String, options: String) -> IO(ResultRow):
  match parts:
    case [depth, rival, confirmed, prior, pool]:
      +accepted = String.eq(state, "submitted")
      do IO<ResultRow>:
        R.require(accepted || String.eq(state, "attempting"), "outcome", "storage", "Unknown Bitcoin state")
        +n : Nat <- depth_value(Nat.read(depth))
        +seen : B.State = B.classify(n, rival, String.eq(confirmed, "1"), String.eq(prior, "1"), String.eq(pool, "1"))
        actions : String = Bool.pick(Unit -> String, accepted && pending(seen), _ => fees(String.split(options, ':')), _ => "")(Unit{})
        row(True{}, S.Bitcoin{seen, accepted}, describe(seen), id, actions)
    case _: invalid()


def btc(state: Tag, empty: Bool, tracked: List<&2, String>, text: String, id: String, options: String) -> IO(ResultRow):
  match state empty tracked:
    case Prepared{} True{} _: row(False{}, S.Bitcoin{B.Missing{}, False{}}, "No attempt recorded.", "", "")
    case Abandoned{} True{} _: row(False{}, S.Bitcoin{B.Missing{}, False{}}, "This plan was abandoned.", "", "")
    case _ False{} parts: tracked_btc(parts, text, id, options)
    case _ _ _: invalid()

def lookup(family: String, +state: String, +txid: String, kind: String, info: String, options: String) -> IO(ResultRow):
  match family:
    case "evm": evm(tag(state), String.is_empty(txid), state, txid, Bool.pick(String, String.eq(kind, "original"), "\"speed_up\",\"cancel\"", ""), info)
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
  "WITH edges(parent,child,kind) AS (" ++ bumps ++ children ++ ") SELECT b.id,b.state," ++ Bool.pick(String, P.has(t, "submissions"), "CASE WHEN s.plan IS NULL THEN '' ELSE nullif(s.txid,'') END", "''") ++
  ",coalesce((SELECT kind FROM edges WHERE child=b.id),'original')," ++
  Bool.pick(String, tracking, "CASE WHEN t.txid IS NULL THEN '0::0:0:'||(b.state='submitted') ELSE depth||':'||coalesce(rival,'')||':'||coalesce(confirmed,0)||':'||prior||':'||pool END", "'0::0:0:'||(b.state='submitted')") ++
  Bool.pick(String, P.has(t, "checked"), ",CASE WHEN b.id=?1 AND b.state='submitted' THEN (" ++ replace ++ ")||':'||(" ++ eligible ++ ")||':'||b.recipients||':'||coalesce((SELECT raw FROM checked WHERE plan=b.id),'') ELSE '' END", ",''") ++ " FROM plans b" ++
  Bool.pick(String, P.has(t, "submissions"), " LEFT JOIN submissions s ON s.plan=b.id", "") ++ Bool.pick(String, tracking, " LEFT JOIN tracked t ON t.name=b.name AND t.txid=s.txid", "") ++
  " WHERE b.id=?1 OR b.id IN (SELECT child FROM edges WHERE parent=?1 UNION SELECT parent FROM edges WHERE child=?1)"

def query(family: String, +t: String, +modern: Bool) -> String:
  match family:
    case "bitcoin": bitcoin(t)
    case "hypercore": "SELECT id,state,'','','','' FROM hyper_plans WHERE id=?"
    case "solana": Bool.pick(String, P.has(t, "sol_attempts"), "SELECT id,CASE WHEN plan IS NULL THEN 'prepared' ELSE coalesce(state,'attempting') END,CASE WHEN plan IS NULL THEN '' ELSE nullif(signature,'') END,'','','' FROM sol_plans LEFT JOIN sol_attempts ON plan=id WHERE id=?", "SELECT id,'prepared','','','','' FROM sol_plans WHERE id=?")
    case _:
      +attempts = P.has(t, "evm_attempts")
      "SELECT e.id,e.state," ++ Bool.pick(String, attempts, "CASE WHEN a.plan IS NULL THEN '' ELSE nullif(a.txid,'') END", "''") ++ "," ++
      Bool.pick(String, modern, "e.kind,coalesce((SELECT w.id FROM evm_plans w WHERE w.original=e.original AND (w.state GLOB 'confirmed at *' OR w.state GLOB 'failed at *')),'')", "'',''") ++
      ", '' FROM evm_plans e" ++ Bool.pick(String, attempts, " LEFT JOIN evm_attempts a ON a.plan=e.id", "") ++ Bool.pick(String, modern, " WHERE e.original=(SELECT original FROM evm_plans WHERE id=?) ORDER BY e.rowid", " WHERE e.id=?")

def column(stmt: U32, i: U32) -> IO(String):
  R.sql(String, "outcome", SQL.stmt.column.text(stmt, i))

def label(item: ResultRow) -> String:
  Row{outcome, _, _, _} = item
  R.quote(S.name(outcome))

def render(+item: ResultRow) -> String:
  Row{_, detail, txid, actions} = item
  label(item) ++ ",\"detail\":" ++ R.quote(detail) ++ ",\"txid\":" ++ R.quote(txid) ++ ",\"actions\":[" ++ actions ++ "]"

def rows(count: Nat, +stmt: U32, +family: String, +id: String, +main: String, related: String, +sep: String) -> IO(String):
  match count:
    case 0n:
      do IO<String>:
        R.require(Bool.not(String.is_empty(main)), "outcome", "storage", "No outcome for this plan")
        return main ++ ",\"related\":[" ++ related ++ "]}"
    case 1n+rest:
      do IO<String>:
        +name : String <- column(stmt, 0)
        state : String <- column(stmt, 1)
        hash : String <- column(stmt, 2)
        +kind : String <- column(stmt, 3)
        info : String <- column(stmt, 4)
        options : String <- column(stmt, 5)
        +item : ResultRow <- lookup(family, state, hash, kind, info, options)
        _ : Bool <- R.sql(Bool, "outcome", SQL.stmt.step(stmt))
        +own : Bool = String.eq(name, id)
        other : String = "{\"name\":" ++ R.quote(name) ++ ",\"kind\":" ++ R.quote(kind) ++ ",\"outcome\":" ++ label(item) ++ "}"
        rows(rest, stmt, family, id, Bool.pick(String, own, render(item), main), Bool.pick(String, own, "", other ++ sep) ++ related, Bool.pick(String, own, sep, ","))



def plans(family: String) -> String:
  match family:
    case "bitcoin": "plans"
    case "solana": "sol_plans"
    case "hypercore": "hyper_plans"
    case _: "evm_plans"

def report(+db: U32, +id: String, saved: P.Saved) -> IO(String):
  P.Saved{+family, profile, _, I.Plan{chain, network, _, name, _}, _, _, identity} = saved
  do IO<String>:
    tables : String <- R.scalar(db, "outcome", "SELECT ','||group_concat(name)||',' FROM sqlite_master WHERE type='table'", [])
    modern : String <- R.scalar(db, "outcome", "SELECT CAST(count(*) AS TEXT) FROM pragma_table_info('evm_plans') WHERE name='kind'", [])
    at : String <- R.scalar(db, "outcome", "SELECT json_quote(CAST(refreshed_at AS TEXT)) FROM " ++ Q.saved(plans(family)) ++ " WHERE id=?", [id])
    +stmt : U32 <- R.sql(U32, "outcome", SQL.stmt.prepare(db, "SELECT *,CAST(count(*) OVER () AS TEXT) FROM (" ++ query(family, tables, String.eq(modern, "1")) ++ ")"))
    R.bind([id], "outcome", stmt, 1)
    found : Bool <- R.sql(Bool, "outcome", SQL.stmt.step(stmt))
    R.require(found, "outcome", "storage", "Missing payment")
    total : String <- column(stmt, 6)
    n : Nat <- depth_value(Nat.read(total))
    body : String <- rows(n, stmt, family, id, "", "", "")
    R.sql(Unit, "outcome", SQL.stmt.finalize(stmt))
    return "{\"identity\":" ++ R.quote(identity) ++ ",\"name\":" ++ R.quote(name) ++ ",\"profile\":" ++ R.quote(profile) ++ ",\"chain\":" ++ R.quote(chain) ++ ",\"network\":" ++ R.quote(network) ++ ",\"checked_at\":" ++ at ++ ",\"outcome\":" ++ body

def run(+db: U32, +id: String) -> IO(String):
  do IO<String>:
    saved : P.Saved <- P.load(db, "outcome", id)
    report(db, id, saved)
