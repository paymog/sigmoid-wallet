import Base
import ./rpc.bend as Rpc
import ./core.bend as Core
import ./store.bend as Store
import ./profile.bend as Profile
import ./watch.bend as W
import ./sol-sync.bend as S
import ../sol/build.bend as B
import ../sol/message.bend as M
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-int@0.2.0.0/int.bend as Int

def live(+node: Core.Node, hash: String, expiry: String) -> IO(Unit):
  do IO<Unit>:
    height : Json.Val <- Rpc.get(node, "getBlockHeight", [S.finalized()])
    now : Int.U64 <- S.amount(Rpc.json(height))
    last : Int.U64 <- S.amount(expiry)
    Input.check(Int.U64.is_le(now, last), "Expired Solana blockhash")
    valid : Json.Val <- Rpc.get(node, "isBlockhashValid", [W.string(hash), S.finalized()])
    W.flag(Json.get(valid, "value"), True{}, "Invalid Solana blockhash")

def budget(+db: U32, +node: Core.Node, payer: String, message: String, value: String, cap: String) -> IO(Unit):
  do IO<Unit>:
    reply : Json.Val <- Rpc.get(node, "getFeeForMessage", [W.string(message), S.finalized()])
    text : String <- Store.scalar(db, "SELECT ?1->'value'", [Rpc.json(reply)])
    +fee : Int.U64 <- S.amount(text)
    limit : Int.U64 <- S.amount(cap)
    Input.check(Int.U64.is_le(fee, limit), "Solana fee exceeds cap")
    funds : Json.Val <- Rpc.get(node, "getBalance", [W.string(payer), S.finalized()])
    balance : String <- Store.scalar(db, "SELECT ?1->'value'", [Rpc.json(funds)])
    +total : Int.U64 <- S.amount(balance)
    +amount : Int.U64 <- S.amount(value)
    Input.check(Int.U64.is_le(amount, total) && Int.U64.is_le(fee, Int.U64.sub(total, amount)), "Insufficient lamports for transfer and fee")

def simulate(db: U32, node: Core.Node, raw: String) -> IO(Unit):
  options : Json.Val = Json.Obj{[(Json.utf8("encoding"), W.string("base64")), (Json.utf8("sigVerify"), Json.Flag{False{}}), (Json.utf8("replaceRecentBlockhash"), Json.Flag{False{}}), (Json.utf8("commitment"), W.string("finalized"))]}
  do IO<Unit>:
    reply : Json.Val <- Rpc.get(node, "simulateTransaction", [W.string(raw), options])
    ok : String <- Store.scalar(db, "SELECT CASE WHEN json_type(?1,'$.value.err')='null' AND coalesce(json_type(?1,'$.value.replacementBlockhash'),'null')='null' THEN 'ok' ELSE 'failed' END", [Rpc.json(reply)])
    Input.check(String.eq(ok, "ok"), "Solana simulation failed or replaced the blockhash")

def save(+db: U32, id: String, name: String, +network: String, address: String, +hash: String, expiry: String, encoded: String, raw: String) -> IO(Unit):
  do IO<Unit>:
    Store.execute(db, "CREATE TABLE IF NOT EXISTS sol_plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,payer TEXT,hash TEXT,expiry TEXT,message TEXT,UNIQUE(network,message))", [])
    Store.execute(db, "INSERT INTO sol_plans VALUES(?,?,?,?,?,?,?)", [id, name, network, address, hash, expiry, encoded])
    Store.finish(db)
    IO.print_err("Review on " ++ network ++ " with --blockhash " ++ hash)
    IO.print(raw)

def run(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [+name, port, +id, recipient, +value, cap, +hash]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        +db : U32 <- Store.open(file)
        +network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='sol'", [name])
        +address : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
        +expiry : String <- Store.scalar(db, "SELECT expiry FROM sol_accounts WHERE name=? AND hash=?", [name, hash])
        +payer : B.Bytes <- S.fixed(address, 32n)
        dest : B.Bytes <- S.fixed(recipient, 32n)
        block : B.Bytes <- S.fixed(hash, 32n)
        amount : Int.U64 <- S.amount(value)
        Input.check(Bool.not(String.eq(value, "0")), "Zero Solana payment")
        +message : B.Bytes = B.message(payer, dest, block, amount)
        _ : M.Request <- Input.accepted(M.Request, M.prepare(message, payer))
        +node : Core.Node <- S.connect(network, port)
        +encoded : String = D.base64_encode(message)
        +raw : String = D.base64_encode(B.unsigned(message))
        budget(db, node, address, encoded, value, cap)
        simulate(db, node, raw)
        live(node, hash, expiry)
        save(db, id, name, network, address, hash, expiry, encoded, raw)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN RECIPIENT LAMPORTS FEE_CAP BLOCKHASH")
