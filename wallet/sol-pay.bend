import Base
import ./batch.bend as Batch
import ./batch-file.bend as Csv
import ../sol/policy.bend as P
import ../sol/shape.bend as H
import ./rpc.bend as Rpc
import ./core.bend as Core
import ./store.bend as Store
import ./profile.bend as Profile
import ./watch.bend as W
import ./sol-sync.bend as S
import ./sol-nonce.bend as Nonce
import ../sol/durable.bend as Durable
import ../sol/durable-prepare.bend as Build
import ./sol-budget.bend as Budget
import ../sol/build.bend as B
import ../sol/message.bend as M
import ../input.bend as Input
import ../decoding.bend as D
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int

def read_flag(value: Maybe<&1, Json.Val>) -> IO(Bool):
  match value:
    case Some{Json.Flag{valid}}:
      IO.pure(Bool, valid)
    case _:
      IO.die(Bool, 1, "Missing Solana blockhash validity")

def valid_hash(node: Core.Node, hash: String) -> IO(Bool):
  do IO<Bool>:
    valid : Json.Val <- Rpc.get(node, "isBlockhashValid", [W.string(hash), S.finalized()])
    read_flag(Json.get(valid, "value"))

def live(+node: Core.Node, hash: String, expiry: String) -> IO(Unit):
  do IO<Unit>:
    height : Json.Val <- Rpc.get(node, "getBlockHeight", [S.finalized()])
    now : Int.U64 <- S.amount(Rpc.json(height))
    last : Int.U64 <- S.amount(expiry)
    Input.check(Int.U64.is_le(now, last), "Expired Solana blockhash")
    valid : Bool <- valid_hash(node, hash)
    Input.check(valid, "Invalid Solana blockhash")

def priced(n: U32, p: Int.U64) -> H.Budget:
  U32{units} = n
  Int.U64{price} = p
  H.Priced{units, price}

def options(args: List<String>) -> IO(H.Budget):
  match args:
    case Nil{}: IO.pure(H.Budget, H.Default{})
    case [limit, +units, price, value]:
      do IO<H.Budget>:
        Input.check(String.eq(limit, "--compute-unit-limit") && String.eq(price, "--compute-unit-price"), "Expected --compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS")
        +n : U32 <- Input.require(U32, U32.read(units), "Invalid compute unit limit")
        Input.check(String.eq(units, U32.show(n)) && U32.is_lt(0, n) && U32.is_le(n, 1400000), "Expected 1 to 1400000 compute units")
        p : Int.U64 <- S.amount(value)
        return priced(n, p)
    case _: IO.die(H.Budget, 2, "Expected --compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS")

def review(fees: H.Fees, quote: Int.U64) -> IO(Unit):
  H.Fees{tip, +rent, +total} = fees
  do IO<Unit>:
    quoted : Word(256n) <- Input.require(Word(256n), Int.Int.checked(256n, Int.Int.add_ov(256n, False{}, Budget.widen(quote), rent)), "Solana quote overflow")
    Input.check(Cmp.is_le(Word.cmp(256n, quoted, total)), "Solana quote exceeds the signature and priority fee bound")
    IO.print_err("Priority fee: " ++ Int.Int.show(256n, False{}, 10, tip) ++ " lamports")
    IO.print_err("Account rent bound: " ++ Int.Int.show(256n, False{}, 10, rent) ++ " lamports")
    IO.print_err("Total fee bound: " ++ Int.Int.show(256n, False{}, 10, total) ++ " lamports")

def budget(+db: U32, +node: Core.Node, payer: String, message: String, value: Maybe<&2, Int.U64>, cap: String, c: H.Creation, b: H.Budget) -> IO(Unit):
  +bill = H.fees(c, b)
  do IO<Unit>:
    fees : H.Fees <- Input.require(H.Fees, bill, "Solana fee overflow")
    check_quote : (Int.U64 -> IO(Unit)) = review(fees)
    reply : Json.Val <- Rpc.get(node, "getFeeForMessage", [W.string(message), S.finalized()])
    text : String <- Store.scalar(db, "SELECT ?1->'value'", [Rpc.json(reply)])
    quote : Int.U64 <- S.amount(text)
    limit : Int.U64 <- S.amount(cap)
    funds : Json.Val <- Rpc.get(node, "getBalance", [W.string(payer), S.finalized()])
    balance : String <- Store.scalar(db, "SELECT ?1->'value'", [Rpc.json(funds)])
    total : Int.U64 <- S.amount(balance)
    Input.check(Budget.budget(value, total, bill, limit), "Solana fee exceeds cap or insufficient lamports")
    check_quote(quote)

def simulation(extra: List<&1, Bytes.Bytes & Json.Val>) -> Json.Val:
  Json.Obj{(Json.utf8("encoding"), W.string("base64")) <> (Json.utf8("sigVerify"), Json.Flag{False{}}) <> (Json.utf8("replaceRecentBlockhash"), Json.Flag{False{}}) <> (Json.utf8("commitment"), W.string("finalized")) <> extra}

def simulate(db: U32, node: Core.Node, raw: String) -> IO(Unit):
  options : Json.Val = simulation([])
  do IO<Unit>:
    reply : Json.Val <- Rpc.get(node, "simulateTransaction", [W.string(raw), options])
    ok : String <- Store.scalar(db, "SELECT CASE WHEN json_type(?1,'$.value.err')='null' AND coalesce(json_type(?1,'$.value.replacementBlockhash'),'null')='null' THEN 'ok' ELSE 'failed' END", [Rpc.json(reply)])
    Input.check(String.eq(ok, "ok"), "Solana simulation failed or replaced the blockhash")

type Anchor is Data:
  Anchor{hash: String, expiry: String, account: String}

def pinned(pair: String & String) -> IO(Anchor):
  (value,account) = pair
  IO.pure(Anchor,Anchor{value,"",account})

def anchor(durable: Bool, +db: U32, node: Core.Node, name: String, network: String, payer: String, id: String, +recipient: String, +hash: String) -> IO(Anchor):
  match durable:
    case False{}:
      do IO<Anchor>:
        expiry : String <- Store.scalar(db, "SELECT expiry FROM sol_accounts WHERE name=? AND hash=?", [name,hash])
        return Anchor{hash,expiry,""}
    case True{}:
      do IO<Anchor>:
        Input.check(Bool.not(String.eq(recipient,"--batch")), "A nonce requires one payment, not a batch")
        pair : String & String <- Nonce.reserve(db,node,name,network,payer,String.drop(hash,6n),id,recipient)
        pinned(pair)

def durable(network: String, payer: B.Bytes, account: String, value: B.Bytes, payment: Durable.Payment, b: H.Budget) -> IO(B.Bytes):
  do IO<B.Bytes>:
    key : B.Bytes <- S.fixed(account,32n)
    a : Durable.Approved <- Input.accepted(Durable.Approved, Build.prepare("sol:" ++ network,payer,key,value,payment,b))
    return Durable.preimage(a)

def save(target: Store.Target, +db: U32, +node: Core.Node, id: String, name: String, +network: String, +address: String, pin: Anchor,
    +message: B.Bytes, +cap: String, amount: Maybe<&2, Int.U64>, c: H.Creation, b: H.Budget, token: Bool) -> IO(Unit):
  Anchor{+hash,+expiry,+account} = pin
  +recent = String.is_empty(account)
  +prefix = Bool.pick(String,recent,"","nonce:") ++ Bool.pick(String,token,"spl:","")
  +encoded = D.base64_encode(message)
  +raw = D.base64_encode(B.unsigned(message))
  do IO<Unit>:
    budget(db, node, address, encoded, amount, cap, c, b)
    simulate(db, node, raw)
    Bool.pick(Unit -> IO(Unit), recent, _ => live(node, hash, expiry), _ => IO.pure(Unit,Unit{}))(Unit{})
    Store.execute(db, "CREATE TABLE IF NOT EXISTS sol_plans(id TEXT PRIMARY KEY,name TEXT,network TEXT,payer TEXT,hash TEXT,expiry TEXT,message TEXT,UNIQUE(network,message))", [])
    Store.add_column(db, "sol_plans", "fee_cap", "TEXT")
    Store.add_column(db, "sol_plans", "nonce_account", "TEXT")
    Store.execute(db, "INSERT INTO sol_plans(id,name,network,payer,hash,expiry,message,fee_cap,nonce_account) VALUES(?,?,?,?,?,?,?,?,?)", [id, name, network, address, hash, expiry, prefix ++ encoded, cap, account])
    IO.print_err("Review on " ++ network ++ " with " ++ Bool.pick(String,recent,"--blockhash ","--nonce " ++ account ++ " --nonce-value ") ++ hash)
    Store.publish(target, db, prefix ++ raw)

def transfer_rows(pair: Batch.Rows & String) -> IO(B.Rows & String):
  (rows, csv) = pair
  IO.pure(B.Rows & String, (Batch.transfers(rows), csv))

def request(batch: Bool, recipient: String, value: String, network: String) -> IO(B.Rows & String):
  match batch:
    case True{}:
      do IO<B.Rows & String>:
        pair : Batch.Rows & String <- Csv.load(value, Batch.Solana{}, network)
        transfer_rows(pair)
    case False{}:
      do IO<B.Rows & String>:
        key : B.Bytes <- S.fixed(recipient, 32n)
        amount : Int.U64 <- S.amount(value)
        return ([M.Transfer{key, B.little(amount)}], "")

def save_batch(csv: String, db: U32, id: String) -> IO(Unit):
  match csv:
    case "": IO.pure(Unit, Unit{})
    case text: Csv.save(db, id, text, "")

def native(rows: B.Rows, network: String, payer: B.Bytes, account: String, block: B.Bytes, b: H.Budget) -> IO(B.Bytes):
  match rows:
    case [M.Transfer{to,units}]: durable(network,payer,account,block,Durable.Sol{to,units},b)
    case _: IO.die(B.Bytes,1,"A nonce requires one payment")

def prepare(target: Store.Target, pair: B.Rows & String, +db: U32, +id: String, name: String, +network: String, +address: String,
    +pin: Anchor, cap: String, +b: H.Budget, node: Core.Node) -> IO(Unit):
  (+rows, csv) = pair
  Anchor{hash,_,+account} = pin
  do IO<Unit>:
    +payer : B.Bytes <- S.fixed(address, 32n)
    +block : B.Bytes <- S.fixed(hash, 32n)
    message : B.Bytes <- Bool.pick(Unit -> IO(B.Bytes), String.is_empty(account), _ => Input.accepted(B.Bytes, P.prepare("sol:" ++ network,payer,rows,block,b)), _ => native(rows,network,payer,account,block,b))(Unit{})
    amount : Word(64n) <- Input.require(Word(64n), B.total(rows), "SOL total overflow")
    save_batch(csv, db, id)
    save(target, db, node, id, name, network, address, pin, message, cap, Some{Int.U64{amount}}, H.Existing{}, b, False{})

def stage(args: List<String>, +target: Store.Target) -> IO(Unit):
  match args:
    case +name <> port <> +id <> +recipient <> value <> +cap <> +hash <> rest:
      do IO<Unit>:
        +b : H.Budget <- options(rest)
        Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid plan ID")
        +db : U32 <- Store.payment(target, name, "sol-sync")
        +network : String <- Store.scalar(db, "SELECT network FROM profiles WHERE name=? AND chain='sol'", [name])
        +address : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
        +node : Core.Node <- S.connect(network,port)
        pin : Anchor <- anchor(String.starts_with(hash,"nonce:"),db,node,name,network,address,id,recipient,hash)
        pair : B.Rows & String <- request(String.eq(recipient, "--batch"), recipient, value, network)
        prepare(target, pair, db, id, name, network, address, pin, cap, b, node)
    case _:
      IO.die(Unit, 2, "Expected NAME PORT PLAN (RECIPIENT LAMPORTS | --batch FILE) FEE_CAP (BLOCKHASH | nonce:ID) [--compute-unit-limit UNITS --compute-unit-price MICRO_LAMPORTS]")

def run(args: List<String>, file: String) -> IO(Unit):
  stage(args, Store.Standalone{file})
