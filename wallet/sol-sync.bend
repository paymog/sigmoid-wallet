import Base
import ./rpc.bend as Rpc
import ./watch.bend as W
import ./core.bend as Core
import ./store.bend as Store
import ./snapshot.bend as Snapshot
import ./preview-binding.bend as P
import ../input.bend as Input
import ../sol/address.bend as Sol
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-int@0.2.0.0/int.bend as Int

def genesis(network: String) -> IO(String):
  match network:
    case "mainnet":
      IO.pure(String, "5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d")
    case "devnet":
      IO.pure(String, "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG")
    case _:
      IO.die(String, 1, "Unknown Solana cluster")

def connect(network: String, port: String) -> IO(Core.Node):
  do IO<Core.Node>:
    root : String <- genesis(network)
    +node : Core.Node <- Rpc.loopback(port)
    result : Json.Val <- Rpc.get(node, "getGenesisHash", [])
    Input.check(Core.equals(result, root), "Wrong Solana cluster genesis")
    return node

def fixed(+text: String, width: Nat) -> IO(D.Octets):
  do IO<D.Octets>:
    Input.check(Nat.is_le(String.length(text), 88n), "Invalid Solana base58 length")
    +bytes : D.Octets <- Input.require(D.Octets, Sol.decode(text), "Invalid Solana base58")
    Input.check(Nat.is_eq(List.length(&2, Nat, bytes), width) && String.eq(Sol.encode(bytes), text), "Wrong Solana data width")
    return bytes

def amount(+text: String) -> IO(Int.U64):
  do IO<Int.U64>:
    +n : Int.U64 <- Input.require(Int.U64, Int.U64.read(text), "Invalid Solana quantity")
    Input.check(String.eq(text, Int.U64.show(n)), "Noncanonical Solana quantity")
    return n

def slot(db: U32, doc: String) -> IO(String):
  do IO<String>:
    +text : String <- Store.scalar(db, "SELECT coalesce(?1->'$.context.slot','')", [doc])
    _ : Int.U64 <- Input.require(Int.U64, P.slot(text), "Invalid Solana slot")
    return text

def columns(+db: U32, +table: String) -> IO(Unit):
  do IO<Unit>:
    Store.refresh_column(db, table)
    count : String <- Store.scalar(db, "SELECT CAST(count(*) AS TEXT) FROM pragma_table_info(?) WHERE name='slot'", [table])
    Bool.pick(Unit -> IO(Unit), String.eq(count, "0"), _ => Store.execute(db, "ALTER TABLE " ++ table ++ " ADD COLUMN slot TEXT", []), _ => IO.pure(Unit, Unit{}))(Unit{})

def finalized() -> Json.Val:
  Json.Obj{[(Json.utf8("commitment"), W.string("finalized"))]}

def rows(xs: List<&1, Json.Val>, +db: U32, +name: String, +index: Nat) -> IO(List<&2, String>):
  match xs:
    case Nil{}:
      IO.pure(List<&2, String>, [])
    case Con{x, rest}:
      do IO<List<&2, String>>:
        +doc : String = Rpc.json(x)
        +sig : String <- Store.scalar(db, "SELECT d->>'signature' FROM (SELECT ? AS d) WHERE json_type(d,'$.signature')='text' AND json_type(d,'$.slot')='integer' AND d->>'slot'>=0 AND d->>'confirmationStatus'='finalized' AND json_type(d,'$.err') IN ('null','object','text')", [doc])
        _ : D.Octets <- fixed(sig, 64n)
        Store.execute(db, "INSERT INTO sol_history SELECT ?1,?2,?3,?4->>'slot',CASE json_type(?4,'$.err') WHEN 'null' THEN 'ok' ELSE 'failed' END", [name, Nat.show(index), sig, doc])
        tail : List<&2, String> <- rows(rest, db, name, 1n+index)
        return sig <> tail

def history(result: Json.Val, db: U32, name: String, +limit: Nat) -> IO(List<&2, String>):
  match result:
    case Json.Arr{items}:
      do IO<List<&2, String>>:
        +signatures : List<&2, String> <- rows(items, db, name, 0n)
        Input.check(Nat.is_le(List.length(&2, String, signatures), limit), "Too many Solana signatures")
        return signatures
    case _:
      IO.die(List<&2, String>, 1, "Invalid signature history")

def show(+db: U32, +name: String) -> IO(Unit):
  do IO<Unit>:
    account : String <- Store.scalar(db, "SELECT 'Balance (lamports): '||balance||char(10)||'Blockhash: '||hash||char(10)||'Last valid block height: '||expiry||char(10)||'Signature history: '||coverage FROM sol_accounts WHERE name=?", [name])
    lines : String <- Store.scalar(db, "SELECT coalesce(group_concat(line,char(10)),'-') FROM (SELECT slot||' '||signature||' '||status AS line FROM sol_history WHERE name=? ORDER BY idx)", [name])
    Store.finish(db)
    IO.print(account ++ "\n" ++ lines)

def local(file: String, +name: String) -> IO(Unit):
  do IO<Unit>:
    db : U32 <- Store.snapshot(file, name, "sol-sync")
    show(db, name)

def run(file: String, +name: String, port: String, +count: String) -> IO(Unit):
  do IO<Unit>:
    +limit : Nat <- Input.require(Nat, Nat.read(count), "Invalid signature limit")
    Input.check(Nat.is_lt(0n, limit) && Nat.is_le(limit, 1000n) && String.eq(count, Nat.show(limit)), "Use 1 to 1000 signatures")
    +db : U32 <- Store.open(file)
    network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='sol'", [name])
    +address : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
    +node : Core.Node <- connect(network, port)
    Store.execute(db, "CREATE TABLE IF NOT EXISTS sol_accounts(name TEXT PRIMARY KEY,balance TEXT,hash TEXT,expiry TEXT,coverage TEXT)", [])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS sol_history(name TEXT,idx INTEGER,signature TEXT,slot INTEGER,status TEXT,PRIMARY KEY(name,signature))", [])
    recent : Json.Val <- Rpc.get(node, "getLatestBlockhash", [finalized()])
    +doc : String = Rpc.json(recent)
    +hash : String <- Store.scalar(db, "SELECT ?1->>'$.value.blockhash' WHERE json_type(?1,'$.value.blockhash')='text'", [doc])
    _ : D.Octets <- fixed(hash, 32n)
    +expiry : String <- Store.scalar(db, "SELECT ?1->'$.value.lastValidBlockHeight'", [doc])
    _ : Int.U64 <- amount(expiry)
    funds : Json.Val <- Rpc.get(node, "getBalance", [W.string(address), finalized()])
    +reply : String = Rpc.json(funds)
    at : String <- slot(db, reply)
    +balance : String <- Store.scalar(db, "SELECT ?1->'value'", [reply])
    _ : Int.U64 <- amount(balance)
    floor : Json.Val <- Rpc.get(node, "getFirstAvailableBlock", [])
    first : Nat <- Input.require(Nat, Nat.read(Rpc.json(floor)), "Invalid first available slot")
    options : Json.Val = Json.Obj{[(Json.utf8("commitment"), W.string("finalized")), (Json.utf8("limit"), W.number(limit))]}
    page : Json.Val <- Rpc.get(node, "getSignaturesForAddress", [W.string(address), options])
    Store.execute(db, "DELETE FROM sol_history WHERE name=?", [name])
    signatures : List<&2, String> <- history(page, db, name, limit)
    columns(db, "sol_accounts")
    Store.execute(db, "INSERT OR REPLACE INTO sol_accounts VALUES(?2,?3,?4,?5,?6,unixepoch(),?1)", at <> Snapshot.sol(name, balance, hash, expiry, first, limit, signatures))
    show(db, name)
