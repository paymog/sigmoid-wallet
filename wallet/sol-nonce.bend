import Base
import ./sol-sync.bend as S
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./store.bend as Store
import ./result.bend as R
import ./core.bend as Core
import ../sol/address.bend as Sol
import ../sol/nonce.bend as N
import ../amount-word.bend as Amount
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-int@0.2.0.0/int.bend as Int

def show(+db: U32, +name: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    Store.token(db, name, id, "sol_nonces", "sol-nonce")
    text : String <- Store.scalar(db, "SELECT network||' nonce account: '||account||char(10)||'Authority (payer): '||authority||char(10)||'Observed nonce: '||nonce||char(10)||'Lamports per signature: '||lamports_per_signature||char(10)||'Finalized slot: '||slot||char(10)||'Observed at (Unix seconds): '||refreshed_at FROM sol_nonces JOIN profiles USING(name,network) WHERE name=? AND id=? AND chain='sol' AND authority=address", [name,id])
    Store.finish(db)
    IO.print(text)


def validate(+db: U32, node: Core.Node, +a: String, payer: String, at: String, state: N.Account) -> IO(String & String & String):
  N.Account{key, value, fee} = state
  do IO<String & String & String>:
    owner : String <- Store.scalar(db, "SELECT CASE WHEN json_type(?1,'$.owner')='text' THEN ?1->>'owner' ELSE '' END", [a])
    Input.check(N.authorized(owner, payer, Sol.encode(key)), "The System program must own the nonce account and the payer must be its authority")
    balance : String <- Store.scalar(db, "SELECT coalesce(?->'lamports','')", [a])
    funds : Int.U64 <- S.amount(balance)
    rent : Json.Val <- Rpc.get(node, "getMinimumBalanceForRentExemption", [W.number(80n), S.finalized()])
    minimum : Int.U64 <- S.amount(Rpc.json(rent))
    Input.check(Int.U64.is_le(minimum, funds), "The nonce account needs enough lamports for rent exemption")
    return (at, (Sol.encode(value), Int.U64.show(Amount.le64(fee))))

def read(+db: U32, +node: Core.Node, account: String, payer: String) -> IO(String & String & String):
  do IO<String & String & String>:
    options : Json.Val = Json.Obj{[(Json.utf8("encoding"), W.string("base64")), (Json.utf8("commitment"), W.string("finalized"))]}
    reply : Json.Val <- Rpc.get(node, "getAccountInfo", [W.string(account), options])
    +doc : String = Rpc.json(reply)
    at : String <- S.slot(db, doc)
    +a : String <- Store.scalar(db, "SELECT coalesce(?->'value','null')", [doc])
    raw : String <- Store.scalar(db, "SELECT CASE WHEN json_type(?1,'$.executable')='false' AND json_array_length(?1,'$.data')=2 AND ?1->>'$.data[1]'='base64' AND json_type(?1,'$.data[0]')='text' AND length(?1->>'$.data[0]')=108 THEN ?1->>'$.data[0]' ELSE '' END", [a])
    bytes : D.Octets <- Input.require(D.Octets, D.base64(raw), "Invalid nonce account data")
    state : N.Account <- Input.require(N.Account, N.decode(bytes), "Expected a non-executable, initialized 80-byte durable nonce account")
    validate(db, node, a, payer, at, state)

def record(+db: U32, +name: String, +id: String, +network: String, +account: String, payer: String, info: String & String & String) -> IO(Unit):
  (at, (+value, fee)) = info
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS sol_nonces(name TEXT NOT NULL,id TEXT NOT NULL,network TEXT NOT NULL,account TEXT NOT NULL,authority TEXT NOT NULL,nonce TEXT NOT NULL,lamports_per_signature TEXT NOT NULL,slot TEXT NOT NULL,refreshed_at INTEGER NOT NULL,PRIMARY KEY(name,id),UNIQUE(network,account))", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS sol_nonce_reservations(network TEXT NOT NULL,account TEXT NOT NULL,nonce TEXT NOT NULL,plan TEXT NOT NULL CHECK(plan<>''),PRIMARY KEY(network,account,nonce))", [])
    duplicate : String <- Store.scalar(db, "SELECT CAST(EXISTS(SELECT 1 FROM sol_nonces WHERE network=? AND account=? AND (name,id)<>(?,?)) AS TEXT)", [network,account,name,id])
    Input.check(String.eq(duplicate, "0"), "This nonce account is already registered on this cluster")
    holder : String <- Store.scalar(db, "SELECT coalesce((SELECT plan FROM sol_nonce_reservations WHERE network=? AND account=? AND nonce<>?), '')", [network,account,value])
    Input.check(String.is_empty(holder), "A plan holds a different nonce for this account. Reconcile it first")
    Store.execute(db, "INSERT INTO sol_nonces VALUES(?,?,?,?,?,?,?,?,unixepoch()) ON CONFLICT(name,id) DO UPDATE SET nonce=excluded.nonce,lamports_per_signature=excluded.lamports_per_signature,slot=excluded.slot,refreshed_at=excluded.refreshed_at WHERE (network,account,authority)=(excluded.network,excluded.account,excluded.authority) AND (length(slot),slot)<(length(excluded.slot),excluded.slot)", [name,id,network,account,payer,value,fee,at])
    changed : String <- Store.scalar(db, "SELECT CAST(changes() AS TEXT)", [])
    Input.check(String.eq(changed, "1"), "Refresh requires the same nonce account and a newer finalized slot")
    show(db, name, id)

def save(file: String, +name: String, port: String, +id: String, +account: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(R.public(id, 64n), "Invalid nonce ID")
    _ : D.Octets <- S.fixed(account, 32n)
    +db : U32 <- Store.open(file)
    +network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='sol'", [name])
    +payer : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
    node : Core.Node <- S.connect(network, port)
    info : String & String & String <- read(db, node, account, payer)
    record(db, name, id, network, account, payer, info)

def run(command: String, file: String, args: List<String>) -> IO(Unit):
  match command:
    case "sol-nonce":
      match args:
        case [name, port, id, account]: save(file, name, port, id, account)
        case _: IO.die(Unit, 2, "Expected NAME PORT ID ADDRESS")
    case _:
      match args:
        case [+name, id]:
          do IO<Unit>:
            db : U32 <- Store.snapshot(file, name, "sol-nonce")
            show(db, name, id)
        case _: IO.die(Unit, 2, "Expected NAME ID")
