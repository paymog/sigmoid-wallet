import Base
import ./sol-pay.bend as Pay
import ./sol-budget.bend as Budget
import ./sol-sync.bend as S
import ./spl.bend as Asset
import ./store.bend as Store
import ./core.bend as Core
import ./watch.bend as W
import ./profile.bend as Profile
import ../sol/checked.bend as Checked
import ../sol/build.bend as B
import ../sol/message.bend as M
import ../sol/token.bend as T
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-int@0.2.0.0/int.bend as Int

def validate(+db: U32, node: Core.Node, +message: B.Bytes) -> IO(Unit):
  +mint = M.address(T.key(message, 100n))
  source = M.address(T.key(message, 36n))
  dest = M.address(T.key(message, 68n))
  payer = M.address(T.key(message, 4n))
  owner = M.address(T.key(message, 132n))
  units = M.amount.word(List.take(&2, Nat, List.drop(&2, Nat, message, 237n), 8n))
  do IO<Unit>:
    +doc : String <- Asset.read(node, [W.string(mint), W.string(source), W.string(dest)])
    +scale : String <- Asset.decimals(db, doc)
    expected : Nat <- Input.require(Nat, List.get(&2, Nat, message, 245n), "Missing token decimals")
    Input.check(String.eq(scale, Nat.show(expected)), "SPL mint decimals changed")
    balance : String <- Asset.balance(db, doc, "1", mint, payer, scale)
    _ : String <- Asset.balance(db, doc, "2", mint, owner, scale)
    funds : Int.U64 <- S.amount(balance)
    Input.check(Budget.units(units, funds), "Zero amount or insufficient SPL balance")

def recheck(token: Bool, +db: U32, +node: Core.Node, msg: String, raw: String) -> IO(Unit):
  match token:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        message : B.Bytes <- Input.require(B.Bytes, D.base64(String.drop(msg, 4n)), "Invalid token plan")
        validate(db, node, message)
        Pay.simulate(db, node, raw)

def run(args: List<String>, file: String) -> IO(Unit):
  match args:
    case [+name, port, +id, +asset, recipient, value, cap, +hash]:
      do IO<Unit>:
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        +db : U32 <- Store.open(file)
        +network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='sol'", [name])
        +address : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
        +expiry : String <- Store.scalar(db, "SELECT expiry FROM sol_accounts WHERE name=? AND hash=?", [name, hash])
        token : String <- Store.scalar(db, "SELECT mint FROM spl WHERE name=? AND id=? AND network=?", [name,asset,network])
        account : String <- Store.scalar(db, "SELECT account FROM spl WHERE name=? AND id=?", [name,asset])
        scale : String <- Store.scalar(db, "SELECT scale FROM spl WHERE name=? AND id=?", [name,asset])
        decimals : Nat <- Input.require(Nat, Nat.read(scale), "Invalid token precision")
        payer : B.Bytes <- S.fixed(address, 32n)
        owner : B.Bytes <- S.fixed(recipient, 32n)
        mint : B.Bytes <- S.fixed(token, 32n)
        block : B.Bytes <- S.fixed(hash, 32n)
        amount : Int.U64 <- S.amount(value)
        t : T.Transfer <- Checked.transfer(payer, mint, owner, block, B.little(amount), decimals)
        +message : B.Bytes = T.message(t)
        Input.check(String.eq(account, M.address(T.key(message, 36n))), "Expected the payer's associated token account")
        +node : Core.Node <- S.connect(network, port)
        validate(db, node, message)
        +encoded : String = D.base64_encode(message)
        +raw : String = D.base64_encode(B.unsigned(message))
        Pay.budget(db, node, address, encoded, None{}, cap)
        Pay.simulate(db, node, raw)
        Pay.live(node, hash, expiry)
        Pay.save(db, id, name, network, address, hash, expiry, "spl:" ++ encoded, "spl:" ++ raw)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN ASSET OWNER UNITS FEE_CAP BLOCKHASH")
