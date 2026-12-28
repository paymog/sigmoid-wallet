import Base
import ./abi.bend as ABI
import ./core.bend as Core
import ./erc20.bend as ERC
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./profile.bend as Profile
import ./rpc.bend as Rpc
import ./store.bend as Store
import ./swap-floor.bend as Floor
import ./watch.bend as W
import ../amount.bend as Amount
import ../amount-word.bend as Bytes
import ../decoding.bend as D
import ../evm/intent.bend as I
import ../input.bend as Input
import ../spend/rules.bend as Rules
import bend-kit-json@0.7.3.3/json.bend as Json

def router() -> String: "0xe592427a0aece92de3edee1f18e0157c05861564"
def factory() -> String: "0x1f98431c8ad98523631ae4a59f267346ea31f984"
def quoter() -> String: "0x61ffe014ba17989e743c5f6cb21bf9697530b21e"
def zero() -> String: "0x0000000000000000000000000000000000000000"

def bounded(+text: String, limit: Nat, +why: String) -> IO(Nat):
  do IO<Nat>:
    Input.check(Nat.is_le(String.length(text), 5n), why)
    +n : Nat <- Input.require(Nat, Nat.read(text), why)
    Input.check(String.eq(Nat.show(n), text) && Nat.is_le(n, limit), why)
    return n

def code(node: Core.Node, state: Domain.Tag, +address: String) -> IO(Unit):
  do IO<Unit>:
    value : Json.Val <- Rpc.get(node, "eth_getCode", [W.string(address), E.tag(state)])
    +raw : String <- E.text(Some{value})
    Input.check(String.starts_with(raw, "0x") && Nat.is_lt(2n, String.length(raw)), "No contract code at " ++ address)
    _ : D.Octets <- Input.require(D.Octets, D.hex(String.drop(raw, 2n)), "Invalid contract code")
    return Unit{}

def scale(+node: Core.Node, +state: Domain.Tag, +token: String) -> IO(String):
  do IO<String>:
    code(node, state, token)
    raw : String <- ERC.call(node, state, token, "0x313ce567")
    +s : String <- Input.require(String, ABI.reply(raw), "Invalid decimals reply")
    _ : Nat <- bounded(s, 255n, "Expected uint8 decimals")
    return s

def address(node: Core.Node, state: Domain.Tag, contract: String, data: String) -> IO(String):
  do IO<String>:
    +raw : String <- ERC.call(node, state, contract, data)
    Input.check(String.starts_with(raw, "0x000000000000000000000000"), "Invalid address reply")
    ERC.contract("0x" ++ String.drop(raw, 26n))

def pair(a: String, b: String) -> String:
  String.repeat("0", 24n) ++ String.drop(a, 2n) ++ String.repeat("0", 24n) ++ String.drop(b, 2n)

def pool(+node: Core.Node, +state: Domain.Tag, +a: String, +b: String, fee: String) -> IO(String):
  do IO<String>:
    code(node, state, router())
    code(node, state, factory())
    code(node, state, quoter())
    source : String <- address(node, state, router(), "0xc45a0155")
    Input.check(String.eq(source, factory()), "Wrong Uniswap router factory")
    +p : String <- address(node, state, factory(), "0x1698ee82" ++ pair(a, b) ++ fee)
    Input.check(Bool.not(String.eq(p, zero())), "No Uniswap pool for this pair and fee")
    code(node, state, p)
    +x : String <- address(node, state, p, "0x0dfe1681")
    +y : String <- address(node, state, p, "0xd21220a7")
    Input.check((String.eq(x, a) && String.eq(y, b)) || (String.eq(x, b) && String.eq(y, a)), "Wrong pool tokens")
    return p

def output(+raw: String) -> IO(D.Octets):
  do IO<D.Octets>:
    Input.check(String.starts_with(raw, "0x") && Nat.is_eq(String.length(raw), 258n), "Expected four quote words")
    _ : D.Octets <- Input.require(D.Octets, D.hex(String.drop(raw, 66n)), "Invalid quote data")
    Input.check(String.starts_with(String.drop(raw, 66n), String.repeat("0", 24n)) && String.starts_with(String.drop(raw, 130n), String.repeat("0", 56n)), "Invalid quote padding")
    Input.require(D.Octets, ABI.decode(String.take(raw, 66n)), "Invalid quote amount")

def fee_word(+fee: String) -> IO(String):
  do IO<String>:
    Input.check(String.eq(fee, "100") || String.eq(fee, "500") || String.eq(fee, "3000") || String.eq(fee, "10000"), "Expected pool fee 100, 500, 3000 or 10000")
    value : Word(256n) <- Input.require(Word(256n), Rules.limit(fee), "Invalid fee")
    return D.hex_encode(Bytes.octets(32n, value, []))

def save(file: String, +name: String, port: String, +id: String, token_in: String, token_out: String, +fee: String, +amount: String, +bps: String, +seconds: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Profile.name_ok(id) && Nat.is_lt(0n, String.length(id)) && Nat.is_le(String.length(id), 64n), "Invalid quote ID")
    +a : String <- ERC.contract(token_in)
    +b : String <- ERC.contract(token_out)
    Input.check(Bool.not(String.eq(a, b) || String.eq(a, zero()) || String.eq(b, zero())), "Expected two different nonzero tokens")
    +tier : String <- fee_word(fee)
    units : Word(256n) <- Input.require(Word(256n), Rules.limit(amount), "Expected decimal base units")
    +input : D.Octets = Bytes.octets(32n, units, [])
    Input.check(String.eq(Amount.decimal(input), amount) && Bool.not(String.eq(amount, "0")), "Expected positive decimal base units")
    slip : Nat <- bounded(bps, 500n, "Expected 0 to 500 whole basis points")
    duration : Nat <- bounded(seconds, 86400n, "Expected 1 to 86400 seconds")
    Input.check(Nat.is_lt(0n, duration), "Expected 1 to 86400 seconds")
    +db : U32 <- Store.open(file)
    +domain : String <- Store.scalar(db, "SELECT chain||':'||network FROM profiles WHERE name=?", [name])
    Input.check(String.eq(domain, "eth:mainnet"), "Swaps require Ethereum mainnet")
    _ : U32 <- Store.payment(Store.Transaction{db}, name, "evm-sync")
    +root : String <- Store.scalar(db, "SELECT genesis FROM evm_accounts WHERE name=?", [name])
    owner : String <- Store.scalar(db, "SELECT address FROM profiles WHERE name=?", [name])
    +account : String <- ERC.contract(owner)
    Input.check(Bool.not(String.eq(account, zero())), "Zero swap recipient")
    +node : Core.Node <- E.connect(db, I.Ethereum{}, port, root)
    header : Json.Val <- Rpc.get(node, "eth_getBlockByNumber", [W.string("latest"), Json.Flag{False{}}])
    +doc : String = Rpc.json(header)
    hash : String <- Store.scalar(db, "SELECT ?->>'hash'", [doc])
    +tip : String <- E.hash(hash)
    height : String <- Store.scalar(db, "SELECT ?->>'number'", [doc])
    +block : String <- E.decimal(height)
    stamp : String <- Store.scalar(db, "SELECT ?->>'timestamp'", [doc])
    +at : String <- E.decimal(stamp)
    +state : Domain.Tag = Domain.Pinned{tip}
    +p : String <- pool(node, state, a, b, tier)
    +sa : String <- scale(node, state, a)
    +sb : String <- scale(node, state, b)
    raw : String <- ERC.call(node, state, quoter(), "0xc6a5026a" ++ pair(a, b) ++ D.hex_encode(input) ++ tier ++ String.repeat("0", 64n))
    +out : D.Octets <- output(raw)
    +quote : String = Amount.decimal(out)
    Input.check(Bool.not(String.eq(quote, "0")), "Zero quoted output")
    m : Word(272n) <- Input.require(Word(272n), Floor.minimum(256n, Bytes.from_le(32n, List.reverse(&2, Nat, out)), slip), "Invalid minimum")
    +minimum : String = Amount.decimal(Bytes.octets(34n, m, []))
    E.check_tip(False{}, db, node, tip, "The block changed. Request a new quote")
    +deadline : String <- Store.scalar(db, "SELECT CAST(? + ? AS TEXT)", [at, seconds])
    fresh : String <- Store.scalar(db, "SELECT CASE WHEN CAST(? AS INTEGER) BETWEEN unixepoch()-300 AND unixepoch()+15 AND CAST(? AS INTEGER)>unixepoch() THEN 'yes' ELSE 'no' END", [at, deadline])
    Input.check(String.eq(fresh, "yes"), "Stale block or expired deadline. Check your node and clock")
    utc : String <- Store.scalar(db, "SELECT datetime(?,'unixepoch')", [deadline])
    Store.execute(db, "CREATE TABLE IF NOT EXISTS swap_quotes(name TEXT,id TEXT,domain TEXT,genesis TEXT,block TEXT,height TEXT,block_time TEXT,account TEXT,token_in TEXT,token_out TEXT,decimals_in TEXT,decimals_out TEXT,fee TEXT,pool TEXT,amount_in TEXT,quote TEXT,bps TEXT,minimum TEXT,deadline TEXT,PRIMARY KEY(name,id))", [])
    Store.execute(db, "INSERT INTO swap_quotes VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT(name,id) DO NOTHING", [name,id,domain,root,tip,block,at,account,a,b,sa,sb,fee,p,amount,quote,bps,minimum,deadline])
    changed : String <- Store.scalar(db, "SELECT CAST(changes() AS TEXT)", [])
    Input.check(String.eq(changed, "1"), "Quote ID already used. Choose a new ID")
    Store.finish(db)
    IO.print("Uniswap v3 quote " ++ id ++ " on " ++ domain ++ " genesis " ++ root ++ "\nBlock " ++ block ++ " " ++ tip ++ " at " ++ at ++ " Unix seconds\nSender and recipient: " ++ account ++ "\nPool: " ++ p ++ "\nPool fee: " ++ fee ++ " per million\nYou send exactly " ++ amount ++ " base units of " ++ a ++ " (" ++ sa ++ " decimals).\nQuoted output: " ++ quote ++ " base units. Slippage: " ++ bps ++ " basis points.\nYou receive at least " ++ minimum ++ " base units of " ++ b ++ " (" ++ sb ++ " decimals), or the swap fails.\nDeadline: " ++ utc ++ " UTC (" ++ deadline ++ "). After this time the swap fails.\nThe price is not checked against another market. Nothing was approved or reserved.")

def run(file: String, args: List<String>) -> IO(Unit):
  match args:
    case [name, port, id, a, b, fee, amount, bps, seconds]:
      save(file, name, port, id, a, b, fee, amount, bps, seconds)
    case _: IO.die(Unit, 2, "Expected NAME PORT ID TOKEN_IN TOKEN_OUT FEE AMOUNT_IN BPS SECONDS")
