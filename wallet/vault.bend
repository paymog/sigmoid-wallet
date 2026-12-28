import Base
import ./abi.bend as ABI
import ./core.bend as Core
import ./delta.bend as Delta
import ./erc20.bend as ERC
import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./result.bend as Result
import ./rpc.bend as Rpc
import ./store.bend as Store
import ./swap.bend as Swap
import ./swap-settlement.bend as S
import ./watch.bend as W
import ../amount.bend as Amount
import ../amount-word.bend as Bytes
import ../decoding.bend as D
import ../evm/intent.bend as I
import ../input.bend as Input
import ../spend/rules.bend as Rules
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Buffer

def Field() -> Data: Maybe<&2, D.Octets>

def decode(reply: Core.Reply) -> IO(Field):
  match reply:
    case Done{Json.Str{b}}: IO.pure(Field, ABI.decode(Buffer.to_string(b)))
    case Done{_}: IO.pure(Field, None{})
    case Fail{Core.Rejected{}}: IO.pure(Field, None{})
    case Fail{_}: IO.die(Field, 1, "Missing or invalid RPC response")

def read(node: Core.Node, state: Domain.Tag, address: String, data: String) -> IO(Field):
  do IO<Field>:
    reply : Core.Reply <- Core.request(node, "eth_call", ERC.params(state,address,data), 10)
    decode(reply)

def show(method: String, value: Field) -> String:
  match value:
    case None{}: "unsupported (" ++ method ++ ")"
    case Some{xs}: Amount.decimal(xs)

def decimals(value: Field) -> String:
  match value:
    case None{}: "unsupported (decimals)"
    case Some{+xs}: Bool.pick(String, String.starts_with(D.hex_encode(xs), String.repeat("0",62n)), Amount.decimal(xs), "unsupported (decimals)")

def difference(unit: String, change: Delta.Change<256n>) -> String:
  match change:
    case Delta.Gain{n}: "\nEstimated fee in " ++ unit ++ ": " ++ Delta.show(Delta.Gain{n})
    case Delta.Loss{n}: "\nPreview exceeds conversion by " ++ Delta.show(Delta.Gain{n}) ++ " " ++ unit ++ ". This is not a fee."

def estimate(unit: String, preview: Field, conversion: Field) -> String:
  match preview conversion:
    case Some{p} Some{c}: difference(unit, Delta.delta(256n,S.word(p),S.word(c)))
    case _ _: "\nFee estimate unavailable."

def warning(xs: D.Octets, limit: Field) -> String:
  match limit:
    case None{}: "\nThe redemption limit is unknown."
    case Some{cap}: Bool.pick(String, Cmp.is_le(Word.cmp(256n,S.word(xs),S.word(cap))), "", "\nYour full balance exceeds the redemption limit.")

def redeem(+node: Core.Node, +state: Domain.Tag, +vault: String, shares: Field, limit: Field) -> IO(String):
  match shares:
    case None{}: IO.pure(String, "\nCannot preview redemption without your share balance.")
    case Some{+xs}:
      do IO<String>:
        +arg : String = D.hex_encode(xs)
        +gross : Field <- read(node,state,vault,"0x07a2d13a" ++ arg)
        +net : Field <- read(node,state,vault,"0x4cdad506" ++ arg)
        return warning(xs,limit) ++ "\nFee-free assets: " ++ show("convertToAssets",gross) ++ "\nAssets you would receive now: " ++ show("previewRedeem",net) ++ estimate("assets",net,gross)

def deposit(+node: Core.Node, +state: Domain.Tag, +vault: String, limit: Field, amount: Maybe<&2,String>) -> IO(String):
  match amount:
    case None{}: IO.pure(String, "")
    case Some{+text}:
      do IO<String>:
        cap : D.Octets <- Input.require(D.Octets,limit,"Deposit limit unsupported (maxDeposit)")
        +value : Word(256n) <- Input.require(Word(256n), Rules.limit(text), "Expected decimal base units")
        +xs : D.Octets = Bytes.octets(32n,value,[])
        Input.check(String.eq(text,Amount.decimal(xs)), "Expected decimal base units")
        Input.check(Cmp.is_le(Word.cmp(256n,value,S.word(cap))), "Amount exceeds maxDeposit")
        +arg : String = D.hex_encode(xs)
        +gross : Field <- read(node,state,vault,"0xc6e6f592" ++ arg)
        +net : Field <- read(node,state,vault,"0xef8b30f7" ++ arg)
        return "\nDeposit in assets: " ++ text ++ "\nFee-free shares: " ++ show("convertToShares",gross) ++ "\nShares you would receive now: " ++ show("previewDeposit",net) ++ estimate("shares",net,gross)

def verify(+node: Core.Node, +state: Domain.Tag, +vault: String, +asset: String) -> IO(Unit):
  do IO<Unit>:
    Swap.code(node,state,vault)
    Swap.code(node,state,asset)
    reply : Field <- read(node,state,vault,"0x38d52e0f")
    named : D.Octets <- Input.require(D.Octets,reply,"Vault asset unsupported (asset)")
    Input.check(String.eq(D.hex_encode(named), String.repeat("0",24n) ++ String.drop(asset,2n)), "Wrong vault asset")

def report(+node: Core.Node, +state: Domain.Tag, +vault: String, +asset: String, account: String, amount: Maybe<&2,String>) -> IO(String):
  do IO<String>:
    verify(node,state,vault,asset)
    +owner : String = String.repeat("0",24n) ++ String.drop(account,2n)
    supply : Field <- read(node,state,vault,"0x18160ddd")
    total : Field <- read(node,state,vault,"0x01e1d114")
    sd : Field <- read(node,state,vault,"0x313ce567")
    ad : Field <- read(node,state,asset,"0x313ce567")
    +shares : Field <- read(node,state,vault,"0x70a08231" ++ owner)
    assets : Field <- read(node,state,asset,"0x70a08231" ++ owner)
    +entry : Field <- read(node,state,vault,"0x402d267d" ++ owner)
    +exit : Field <- read(node,state,vault,"0xd905777e" ++ owner)
    incoming : String <- deposit(node,state,vault,entry,amount)
    outgoing : String <- redeem(node,state,vault,shares,exit)
    return "\nVault: " ++ vault ++ "\nAsset: " ++ asset ++ "\nShare decimals: " ++ decimals(sd) ++ "\nAsset decimals: " ++ decimals(ad) ++ "\nTotal shares: " ++ show("totalSupply",supply) ++ "\nTotal assets: " ++ show("totalAssets",total) ++ "\nYour shares: " ++ show("balanceOf",shares) ++ "\nYour assets: " ++ show("balanceOf",assets) ++ "\nDeposit limit in assets: " ++ show("maxDeposit",entry) ++ "\nRedemption limit in shares: " ++ show("maxRedeem",exit) ++ outgoing ++ incoming

def lower_bound(hyper: Bool, +db: U32, node: Core.Node, name: String) -> IO(Unit):
  match hyper:
    case False{}: IO.pure(Unit,Unit{})
    case True{}:
      do IO<Unit>:
        tip : String <- Store.scalar(db,"SELECT tip FROM evm_accounts WHERE name=?",[name])
        E.check_tip(True{},db,node,tip,"Stale HyperEVM snapshot. Sync again")

def inspect(file: String, +name: String, port: String, v: String, a: String, amount: Maybe<&2,String>) -> IO(Unit):
  do IO<Unit>:
    +vault : String <- ERC.contract(v)
    +asset : String <- ERC.contract(a)
    Input.check(Bool.not(String.eq(vault,asset) || String.eq(vault,Swap.zero()) || String.eq(asset,Swap.zero())), "Expected distinct nonzero vault and asset addresses")
    +db : U32 <- Result.open(file,"")
    _ : U32 <- Store.payment(Store.Transaction{db},name,"evm-sync")
    +domain : String <- Store.scalar(db,"SELECT chain||':'||network FROM profiles WHERE name=?",[name])
    +net : I.Network <- E.network(domain)
    root : String <- Store.scalar(db,"SELECT genesis FROM evm_accounts WHERE name=?",[name])
    sender : String <- Store.scalar(db,"SELECT address FROM profiles WHERE name=?",[name])
    +account : String <- ERC.contract(sender)
    +node : Core.Node <- E.connect(db,net,port,root)
    lower_bound(Domain.hyper(net),db,node,name)
    header : Json.Val <- Rpc.get(node,"eth_getBlockByNumber",[W.string("latest"),Json.Flag{False{}}])
    +doc : String = Rpc.json(header)
    hash : String <- Store.scalar(db,"SELECT ?->>'hash'",[doc])
    +tip : String <- E.hash(hash)
    stamp : String <- Store.scalar(db,"SELECT ?->>'timestamp'",[doc])
    at : String <- E.decimal(stamp)
    body : String <- report(node,Domain.Pinned{tip},vault,asset,account,amount)
    E.check_tip(False{},db,node,tip,"The block changed. Read the vault again")
    fresh : String <- Store.scalar(db,"SELECT CASE WHEN CAST(? AS INTEGER) BETWEEN unixepoch()-300 AND unixepoch()+15 THEN 'yes' ELSE 'no' END",[at])
    Input.check(String.eq(fresh,"yes"),"Stale block. Check your node and clock")
    Store.finish(db)
    IO.print(domain ++ " block " ++ tip ++ "\nAccount: " ++ account ++ "\nAmounts in base units." ++ body ++ "\nThe vault reports both conversions and previews. They round down. The difference estimates fees.\nA preview is not a guarantee. The vault can change its rate, fees or code.")

def usage() -> String: "evm-vault NAME PORT VAULT ASSET [AMOUNT]"

def run(file: String, args: List<String>) -> IO(Unit):
  match args:
    case [name,port,vault,asset]: inspect(file,name,port,vault,asset,None{})
    case [name,port,vault,asset,amount]: inspect(file,name,port,vault,asset,Some{amount})
    case _: IO.die(Unit,2,usage())
