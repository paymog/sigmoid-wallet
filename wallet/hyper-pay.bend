import Base
import ./hyper.bend as H
import ./store.bend as Store
import ./core.bend as Core
import ./profile.bend as Profile
import ./rpc.bend as Rpc
import ../hype/amount.bend as Amount
import ../hype/intent.bend as I
import ../hype/address.bend as Address
import ../input.bend as Input
import bend-kit-int@0.2.0.0/int.bend as Int

def shortfall(+escrow: Int.U64) -> String:
  held = " HyperCore holds " ++ Int.U64.show(escrow) ++ " (10^-8 HYPE) in escrow until this account is activated."
  "Invalid amount or insufficient available HYPE." ++ Bool.pick(String, Int.U64.is_zero(escrow), "", held)

def stage(+target: Store.Target, +name: String, port: String, +id: String, +dest: String, +amount: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
    +db : U32 <- Store.begin(target)
    +network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='hype' AND network IN ('mainnet','testnet')", [name])
    +main : Bool = String.eq(network, "mainnet")
    +sender : String <- Store.scalar(db, "SELECT lower(address) FROM profiles WHERE name=?", [name])
    Input.check(Bool.not(String.eq(sender, dest) || String.eq(dest, "0x0000000000000000000000000000000000000000")), "Invalid HYPE destination")
    +node : Core.Node <- Rpc.loopback(port)
    +index : String <- H.metadata(db, node, main)
    +spot : String <- H.state(node, sender)
    available : Maybe<&2, Int.U64> <- H.available(db, spot, index)
    escrow : Int.U64 <- H.escrowed(db, spot, index)
    Input.check(Amount.admits(Amount.decode(amount), available), shortfall(escrow))
    Store.execute(db, "CREATE TABLE IF NOT EXISTS hyper_plans(id TEXT PRIMARY KEY,network TEXT,sender TEXT,nonce INTEGER,action TEXT,state TEXT DEFAULT 'prepared',UNIQUE(network,sender,nonce))", [])
    Store.execute(db, "CREATE UNIQUE INDEX IF NOT EXISTS hyper_pending ON hyper_plans(network,sender) WHERE state NOT IN ('confirmed','rejected')", [])
    +time : String <- Store.scalar(db, "SELECT now FROM (SELECT strftime('%s','now')||substr(strftime('%f','now'),4,3) AS now) WHERE CAST(now AS INTEGER)>coalesce((SELECT max(nonce) FROM hyper_plans WHERE network=? AND sender=?),0)", [network, sender])
    a : I.Action <- IO.pass(I.Action, Address.prepare(main, dest, amount, time))
    +action : String = I.unsigned(a)
    Store.execute(db, "INSERT INTO hyper_plans(id,network,sender,nonce,action) VALUES(?,?,?,?,?)", [id, network, sender, time, action])
    Store.publish(target, db, action)

def run(file: String, +name: String, port: String, +id: String, +dest: String, +amount: String) -> IO(Unit):
  stage(Store.Standalone{file}, name, port, id, dest, amount)
