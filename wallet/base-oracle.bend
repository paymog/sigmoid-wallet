import Base
import ./base-fees.bend as F

import ./evm.bend as E
import ./evm-domain.bend as Domain
import ./erc20.bend as ERC
import ./abi.bend as ABI
import ./store.bend as Store
import ./result.bend as R
import ./core.bend as Core
import ../input.bend as Input
import ../evm/intent.bend as I
import ../decoding.bend as D
import ../amount-word.bend as A
import bend-kit-int@0.2.0.0/int.bend as Int

def call(node: Core.Node, block: String, data: String) -> IO(String):
  ERC.call(node,Domain.Pinned{block},"0x420000000000000000000000000000000000000f",data)

def version(minor: String) -> String:
  "0x00000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000005312e3" ++ minor ++ "2e30000000000000000000000000000000000000000000000000000000"

def active(node: Core.Node, block: String, selector: String) -> IO(Unit):
  do IO<Unit>:
    raw : String <- call(node,block,selector)
    ok : Bool <- Input.require(Bool,ABI.boolean(ABI.reply(raw)),"Invalid Base fork flag")
    Input.check(ok,"Unsupported Base fork")

def fork(+node: Core.Node, +block: String) -> IO(Bool):
  do IO<Bool>:
    raw : String <- call(node,block,"0x54fd4d50")
    +v : String = D.hex_text(raw)
    +jovian : Bool = String.eq(v,version("6"))
    +operator : Bool = jovian || String.eq(v,version("4"))
    Input.check(operator || String.eq(v,version("3")),"Missing or unsupported Base fee oracle")
    active(node,block,"0x960e3a23")
    Bool.pick(Unit -> IO(Unit),operator,_ => active(node,block,"0xb54501bc"),_ => IO.pure(Unit,Unit{}))(Unit{})
    Bool.pick(Unit -> IO(Unit),jovian,_ => active(node,block,"0x105d0b81"),_ => IO.pure(Unit,Unit{}))(Unit{})
    return operator

def read_fee(node: Core.Node, block: String, selector: String, n: Nat) -> IO(I.Octets):
  do IO<I.Octets>:
    raw : String <- call(node,block,selector ++ D.hex_encode(A.octets(32n,Int.Int.bits(256n,n),[])))
    Input.require(I.Octets,ABI.decode(raw),"Invalid Base fee. Expected one 32-byte word")

def le(xs: I.Octets) -> I.Octets:
  List.reverse(&2,Nat,xs)

def context(base: Bool, db: U32, node: Core.Node, block: String) -> IO(Maybe<&2,Bool>):
  match base:
    case False{}: IO.pure(Maybe<&2,Bool>,None{})
    case True{}:
      do IO<Maybe<&2,Bool>>:
        operator : Bool <- fork(node,block)
        Store.execute(db,"CREATE TABLE IF NOT EXISTS base_fees(plan TEXT PRIMARY KEY,raw TEXT NOT NULL,block TEXT NOT NULL,data TEXT NOT NULL,operator TEXT NOT NULL)",[])
        return Some{operator}

def current(operator: Bool, +node: Core.Node, +block: String, size: Nat, +gas: Nat, price: I.Octets) -> IO(F.Quote):
  do IO<F.Quote>:
    # getL1FeeUpperBound adds 68 bytes for parity, r, s and RLP length growth.
    d : I.Octets <- read_fee(node,block,"0xf1c7a58b",size)
    o : I.Octets <- Bool.pick(Unit -> IO(I.Octets),operator,_ => read_fee(node,block,"0x275aedd2",gas),_ => IO.pure(I.Octets,A.octets(32n,Word.zero(256n),[])))(Unit{})
    return F.quote(32n,gas,le(price),le(d),le(o))

def save(+q: F.Quote, db: U32, id: String, unsigned: String, block: String) -> IO(F.Quote):
  F.Quote{_,d,o} = q
  do IO<F.Quote>:
    Store.execute(db,"INSERT INTO base_fees VALUES(?,?,?,?,?)",[id,unsigned,block,"0x" ++ D.hex_encode(le(d)),"0x" ++ D.hex_encode(le(o))])
    return q

def estimate(base: Maybe<&2,Bool>, db: U32, node: Core.Node, +block: String, id: String, unsigned: String, size: Nat, gas: Nat, price: I.Octets) -> IO(F.Quote):
  match base:
    case None{}: IO.pure(F.Quote,F.Quote{[],[],[]})
    case Some{operator}:
      do IO<F.Quote>:
        quote : F.Quote <- current(operator,node,block,size,gas,price)
        save(quote,db,id,unsigned,block)

def size(+text: String) -> Nat:
  offset = Bool.pick(Nat,String.starts_with(text,"approve:"),10n,Bool.pick(Nat,String.starts_with(text,"erc20:") || String.starts_with(text,"vault:"),8n,2n))
  Nat.div(Nat.sub(String.length(text),offset),2n)

def planned(base: Bool, db: U32, id: String) -> IO(Unit):
  match base:
    case False{}: IO.pure(Unit,Unit{})
    case True{}:
      do IO<Unit>:
        saved : Bool <- R.present(~Store.get,db,"","base_fees","plan=? AND EXISTS(SELECT 1 FROM evm_plans e WHERE e.id=base_fees.plan AND e.raw=base_fees.raw AND e.block=base_fees.block)",[id])
        Input.check(saved,"Missing Base fee estimate")

def check(base: Bool, +db: U32, node: Core.Node, +block: String, +q: F.Quote, value: I.Octets, balance: I.Octets, cap: I.Octets) -> IO(String):
  match base:
    case False{}: IO.pure(String,"")
    case True{}:
      do IO<String>:
        Input.check(F.permitted(32n,q,value,le(balance),le(cap)),"Insufficient balance for value, execution and twice the estimated Base data and operator fees, or gas budget exceeded")
        E.check_tip(False{},db,node,block,"Stale EVM snapshot. Sync again")
        return F.report(q,block)

def output(unsigned: String, report: String) -> String:
  match report:
    case "": unsigned
    case text: unsigned ++ "\nBase fee estimate (wei). Only execution is capped. Data and operator fees can rise at inclusion. Balance margin: 100% of both estimates.\n" ++ text
