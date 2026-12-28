import Base
import ../sol/shape.bend as H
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

def destination(missing: Bool, db: U32, doc: String, mint: String, owner: String, scale: String) -> IO(H.Creation):
  match missing:
    case True{}: IO.pure(H.Creation, H.Idempotent{})
    case False{}:
      do IO<H.Creation>:
        _ : String <- Asset.balance(db, doc, "2", mint, owner, scale)
        return H.Existing{}

def validate(+db: U32, node: Core.Node, transfer: T.Transfer) -> IO(H.Creation):
  T.Checked{payer, source, dest, token, owner, _, units, expected} = transfer
  +mint = M.address(token)
  do IO<H.Creation>:
    +doc : String <- Asset.read(node, [W.string(mint), W.string(M.address(source)), W.string(M.address(dest))])
    kind : String <- Store.scalar(db, "SELECT json_type(?1,'$.value[2]') WHERE json_array_length(?1,'$.value')=3 AND json_type(?1,'$.value[2]') IN ('object','null')", [doc])
    +scale : String <- Asset.decimals(db, doc)
    Input.check(String.eq(scale, Nat.show(expected)), "SPL mint decimals changed")
    balance : String <- Asset.balance(db, doc, "1", mint, M.address(payer), scale)
    funds : Int.U64 <- S.amount(balance)
    Input.check(Budget.units(M.amount.word(units), funds), "Zero amount or insufficient SPL balance")
    destination(String.eq(kind, "null"), db, doc, mint, M.address(owner), scale)

def reconstruct(fields: H.Fields, +message: B.Bytes) -> IO(T.Transfer):
  H.Fields{block, units, decimals, c, b} = fields
  do IO<T.Transfer>:
    +t : T.Transfer <- Checked.transfer(T.key(message, 4n), H.mint(message), H.owner(message), block, units, decimals)
    Input.check(M.same(message, H.token_message(t, c, b)), "Invalid token plan")
    return t

def saved(+fields: H.Fields, message: B.Bytes, +db: U32, +node: Core.Node, raw: String) -> IO(Unit):
  H.Fields{_, _, _, c, _} = fields
  do IO<Unit>:
    t : T.Transfer <- reconstruct(fields, message)
    now : H.Creation <- validate(db, node, t)
    Input.check(H.creates(c) || Bool.not(H.creates(now)), "Missing SPL recipient account")
    Pay.simulate(db, node, raw)

def recheck(token: Bool, +db: U32, +node: Core.Node, msg: String, raw: String) -> IO(Unit):
  match token:
    case False{}:
      IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        +message : B.Bytes <- Input.require(B.Bytes, D.base64(String.drop(msg, 4n)), "Invalid token plan")
        fields : H.Fields <- Input.accepted(H.Fields, H.fields(message, T.key(message, 4n)))
        saved(fields, message, db, node, raw)

def stage(args: List<String>, +target: Store.Target) -> IO(Unit):
  match args:
    case +name <> port <> +id <> +asset <> recipient <> value <> +cap <> +hash <> rest:
      do IO<Unit>:
        +b : H.Budget <- Pay.options(rest)
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        +db : U32 <- Store.payment(target, name, "sol-sync")
        Store.token(db, name, asset, "spl", "sol-token")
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
        +t : T.Transfer <- Checked.transfer(payer, mint, owner, block, B.little(amount), decimals)
        +node : Core.Node <- S.connect(network, port)
        +c : H.Creation <- validate(db, node, t)
        +message : B.Bytes = H.token_message(t, c, b)
        Input.check(String.eq(account, M.address(T.key(message, 36n))), "Expected the payer's associated token account")
        +encoded : String = D.base64_encode(message)
        +raw : String = D.base64_encode(B.unsigned(message))
        Pay.budget(db, node, address, encoded, None{}, cap, c, b)
        Pay.simulate(db, node, raw)
        Pay.live(node, hash, expiry)
        Pay.save(target, db, id, name, network, address, hash, expiry, "spl:" ++ encoded, "spl:" ++ raw, cap)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN ASSET OWNER UNITS FEE_CAP BLOCKHASH [--compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS]")

def run(args: List<String>, file: String) -> IO(Unit):
  stage(args, Store.Standalone{file})
