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
import ../sol/durable.bend as Durable
import ../sol/policy.bend as P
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

def matches(t: T.Transfer, src: B.Bytes, dst: B.Bytes) -> Bool:
  T.Checked{_,s,d,_,_,_,_,_} = t
  M.same(s,src) && M.same(d,dst)

def checked_nonce(payment: Durable.Payment, +db: U32, +node: Core.Node, +message: B.Bytes, raw: String) -> IO(Unit):
  match payment:
    case Durable.Sol{_,_}: IO.die(Unit,1,"Expected a token transfer")
    case Durable.Spl{src,dst,mint,owner,units,n,c}:
      do IO<Unit>:
        +t : T.Transfer <- Checked.transfer(T.key(message,4n),mint,owner,H.block(message),units,n)
        Input.check(matches(t,src,dst),"Invalid nonce token accounts")
        now : H.Creation <- validate(db,node,t)
        Input.check(H.creates(c) || Bool.not(H.creates(now)), "Missing SPL recipient account")
        Pay.simulate(db,node,raw)

def durable_recheck(token: Bool, db: U32, node: Core.Node, msg: String, raw: String) -> IO(Unit):
  match token:
    case False{}: IO.pure(Unit,Unit{})
    case True{}:
      do IO<Unit>:
        +message : B.Bytes <- Input.require(B.Bytes,D.base64(String.drop(msg,10n)),"Invalid nonce token plan")
        +xs : B.Bytes = List.drop(&2,Nat,Durable.body(message),11n)
        payment : Durable.Payment = Durable.read(P.Spl{T.key(message,68n),T.key(message,100n)},message,Durable.skip(H.budget(xs),xs))
        checked_nonce(payment,db,node,message,raw)

def source(t: T.Transfer) -> String:
  T.Checked{_,src,_,_,_,_,_,_} = t
  M.address(src)

def build(recent: Bool, network: String, account: String, +t: T.Transfer, c: H.Creation, b: H.Budget) -> IO(B.Bytes):
  match recent:
    case True{}: IO.pure(B.Bytes,H.token_message(t,c,b))
    case False{}:
      T.Checked{payer,src,dst,mint,owner,value,units,n} = t
      Pay.durable(network,payer,account,value,Durable.Spl{src,dst,mint,owner,units,n,c},b)

def payment(+pin: Pay.Anchor, +db: U32, +node: Core.Node, +network: String, address: String, payer: B.Bytes, mint: B.Bytes, owner: B.Bytes, amount: Int.U64, decimals: Nat, account: String, +b: H.Budget, target: Store.Target, id: String, name: String, cap: String) -> IO(Unit):
  Pay.Anchor{value_hash,_,+nonce} = pin
  do IO<Unit>:
    block : B.Bytes <- S.fixed(value_hash,32n)
    +t : T.Transfer <- Checked.transfer(payer,mint,owner,block,B.little(amount),decimals)
    +c : H.Creation <- validate(db,node,t)
    Input.check(String.eq(account, source(t)), "Expected the payer's associated token account")
    message : B.Bytes <- build(String.is_empty(nonce),network,nonce,t,c,b)
    Pay.save(target,db,node,id,name,network,address,pin,message,cap,None{},c,b,True{})

def stage(args: List<String>, +target: Store.Target) -> IO(Unit):
  match args:
    case +name <> port <> +id <> +asset <> +recipient <> value <> +cap <> +hash <> rest:
      do IO<Unit>:
        +b : H.Budget <- Pay.options(rest)
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        +db : U32 <- Store.payment(target, name, "sol-sync")
        Store.token(db, name, asset, "spl", "sol-token")
        +network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='sol'", [name])
        +address : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
        +node : Core.Node <- S.connect(network,port)
        +pin : Pay.Anchor <- Pay.anchor(String.starts_with(hash,"nonce:"),db,node,name,network,address,id,recipient,hash)
        token : String <- Store.scalar(db, "SELECT mint FROM spl WHERE name=? AND id=? AND network=?", [name,asset,network])
        account : String <- Store.scalar(db, "SELECT account FROM spl WHERE name=? AND id=?", [name,asset])
        scale : String <- Store.scalar(db, "SELECT scale FROM spl WHERE name=? AND id=?", [name,asset])
        decimals : Nat <- Input.require(Nat, Nat.read(scale), "Invalid token precision")
        payer : B.Bytes <- S.fixed(address, 32n)
        owner : B.Bytes <- S.fixed(recipient, 32n)
        mint : B.Bytes <- S.fixed(token, 32n)
        amount : Int.U64 <- S.amount(value)
        payment(pin,db,node,network,address,payer,mint,owner,amount,decimals,account,b,target,id,name,cap)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN ASSET OWNER UNITS FEE_CAP (BLOCKHASH | nonce:ID) [--compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS]")

def run(args: List<String>, file: String) -> IO(Unit):
  stage(args, Store.Standalone{file})
