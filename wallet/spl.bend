import Base
import ./sol-sync.bend as S
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./core.bend as Core
import ./store.bend as Store
import ./profile.bend as Profile
import ../sol/asset.bend as A
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-int@0.2.0.0/int.bend as Int

def read(node: Core.Node, keys: List<&1, Json.Val>) -> IO(String):
  do IO<String>:
    reply : Json.Val <- Rpc.get(node, "getMultipleAccounts", [Json.Arr{keys}, Json.Obj{[(Json.utf8("encoding"), W.string("jsonParsed")), (Json.utf8("commitment"), W.string("finalized"))]}])
    return Rpc.json(reply)

def decimals(+db: U32, doc: String) -> IO(String):
  do IO<String>:
    +scale : String <- Store.scalar(db, "SELECT a->'$.data.parsed.info.decimals' FROM (SELECT ?1->'$.value[0]' a) WHERE a->>'owner'=?2 AND a->>'space'=82 AND a->>'$.data.parsed.type'='mint' AND json_type(a,'$.data.parsed.info.isInitialized')='true' AND json_type(a,'$.data.parsed.info.decimals')='integer'", [doc, A.program()])
    +n : Nat <- Input.require(Nat, Nat.read(scale), "Invalid SPL decimals")
    Input.check(Nat.is_le(n, 255n) && String.eq(scale, Nat.show(n)), "Expected SPL uint8 decimals")
    return scale

def balance(+db: U32, doc: String, index: String, mint: String, owner: String, scale: String) -> IO(String):
  do IO<String>:
    +info : String <- Store.scalar(db, "SELECT a->'$.data.parsed.info' FROM (SELECT ?1->('$.value['||?2||']') a) WHERE a->>'owner'=?3 AND a->>'space'=165 AND a->>'$.data.parsed.type'='account' AND a->>'$.data.parsed.info.state'='initialized'", [doc,index,A.program()])
    m : String <- Store.scalar(db, "SELECT ?->>'mint'", [info])
    o : String <- Store.scalar(db, "SELECT ?->>'owner'", [info])
    s : String <- Store.scalar(db, "SELECT ?->'$.tokenAmount.decimals'", [info])
    Input.check(A.accepts(mint, owner, scale, m, o, s), "Wrong SPL mint, owner or decimals")
    +units : String <- Store.scalar(db, "SELECT ?->>'$.tokenAmount.amount'", [info])
    _ : Int.U64 <- S.amount(units)
    return units

def show(+db: U32, name: String, id: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- Store.scalar(db, "SELECT network||' mint: '||mint||' account: '||account||' decimals: '||scale||' base units: '||units FROM spl JOIN profiles USING(name,network) WHERE name=? AND id=? AND chain='sol'", [name,id])
    Store.finish(db)
    IO.print(text)

def local(file: String, +name: String, id: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.snapshot(file, name, "sol-token")
    show(db, name, id)

def run(file: String, +name: String, port: String, +id: String, +mint: String, +account: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid asset ID")
    _ : D.Octets <- S.fixed(mint, 32n)
    _ : D.Octets <- S.fixed(account, 32n)
    +db : U32 <- Store.open(file)
    +network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='sol'", [name])
    owner : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
    node : Core.Node <- S.connect(network, port)
    +doc : String <- read(node, [W.string(mint), W.string(account)])
    at : String <- S.slot(db, doc)
    +scale : String <- decimals(db, doc)
    units : String <- balance(db, doc, "1", mint, owner, scale)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS spl(name TEXT,id TEXT,network TEXT,mint TEXT,account TEXT,scale TEXT,units TEXT,PRIMARY KEY(name,id),UNIQUE(name,network,account))", [])
    S.columns(db, "spl")
    Store.execute(db, "INSERT INTO spl VALUES(?,?,?,?,?,?,?,unixepoch(),?) ON CONFLICT(name,id) DO UPDATE SET units=excluded.units,refreshed_at=excluded.refreshed_at,slot=excluded.slot WHERE (network,mint,account,scale)=(excluded.network,excluded.mint,excluded.account,excluded.scale)", [name,id,network,mint,account,scale,units,at])
    _ : String <- Store.scalar(db, "SELECT 'ok' WHERE changes()=1", [])
    show(db, name, id)
