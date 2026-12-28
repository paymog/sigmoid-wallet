import Base
import ./connect-call.bend as C
import ./connect-relay.bend as L
import ./connect-crypto.bend as K
import ./evm-pay.bend as Pay
import ./erc20.bend as Asset
import ../evm/intent.bend as I
import ../evm/typed-json.bend as J
import ../evm/typed.bend as T
import ../evm/typed-schema.bend as Schema
import ../evm/vote.bend as V
import ../amount.bend as Amount
import ../decoding.bend as D
import ../input.bend as Input
import bend-kit-bytes@0.3.3.5/bytes.bend as B
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-json@0.7.3.3/json.bend as Json

type Request is Data:
  Send{intent: C.Intent}
  Ballot{text: String, governor: I.Octets, lines: V.Lines, document: T.Document}

def hex(b: I.Octets) -> String: "0x" ++ D.hex_encode(b)

def fields(payment: C.Payment) -> String:
  match payment:
    case C.Native{to,v}: "Native transfer to " ++ hex(to) ++ ", wei: " ++ Amount.decimal(v)
    case C.Transfer{t,to,u}: "ERC-20 transfer from contract " ++ hex(t) ++ " to " ++ hex(to) ++ ", base units: " ++ Amount.decimal(u)
    case C.Approve{t,to,u}: "ERC-20 approval on " ++ hex(t) ++ " for spender " ++ hex(to) ++ ", base units: " ++ Amount.decimal(u)

def describe(r: Request) -> String:
  match r:
    case Send{C.Intent{_,_,p}}: fields(p) ++ "\nThe application's fees, gas and nonce are not used."
    case Ballot{_,_,lines,_}: "Unverified governor. Check the address independently.\n" ++ String.join(lines,"\n")

def address(s: String) -> IO(I.Octets):
  do IO<I.Octets>:
    text : String <- Asset.contract(s)
    Input.require(I.Octets,D.hex(String.drop(text,2n)),"Invalid address")

def option(db: U32,tx: String,key: String,fallback: String) -> IO(String):
  L.sql(db,"SELECT coalesce(json_extract(?,?),?)",[tx,"$." ++ key,fallback])

def ignored(+db: U32,+tx: String,keys: List<String>) -> IO(Unit):
  match keys:
    case []: IO.pure(Unit,Unit{})
    case +key <> rest:
      do IO<Unit>:
        raw : String <- option(db,tx,key,"0x0")
        bytes : I.Octets <- Pay.number(raw)
        narrow : Bool = String.eq(key,"nonce") || String.eq(key,"gas")
        L.check(Bool.not(narrow) || Nat.is_le(List.length(&2,Nat,bytes),8n),"Invalid nonce or gas limit")
        ignored(db,tx,rest)

def checksum(s: String,h: String) -> String:
  match s h:
    case SCon{+c,t} SCon{Chr{n},rest}: SCon{Bool.pick(Char,U32.is_ge(n,56),Char.to_upper(c),c),checksum(t,rest)}
    case _ _: ""

def keccak(bytes: B.Bytes) -> IO(B.Bytes):
  B.Bytes{n,a} = bytes
  K.output(Crypto.digest.words("KECCAK-256",n,a))

def checks(xs: List<&2,String>) -> IO(Unit):
  match xs:
    case []: IO.pure(Unit,Unit{})
    case +s <> rest:
      +lower = D.hex_text(s)
      do IO<Unit>:
        hash : B.Bytes <- keccak(B.from_string(lower))
        L.check(String.eq(s,checksum(lower,B.to_hex(hash))),"Invalid EIP-55 checksum")
        checks(rest)

def pinned(a: J.Atomic) -> IO(I.Octets):
  J.Atomic{word,xs} = a
  do IO<I.Octets>:
    checks(xs)
    return List.drop(&2,Nat,word,12n)

def pin(contract: String) -> IO(I.Octets):
  do IO<I.Octets>:
    a : J.Atomic <- Input.require(J.Atomic,J.scalar(Schema.Address{},J.Str{contract}),"Invalid governor address")
    pinned(a)

def checked_address(+s: String) -> IO(I.Octets):
  +digits = String.drop(s,2n)
  pin(Bool.pick(String,String.eq(digits,String.to_upper(digits)),D.hex_text(s),s))

def transaction(+db: U32,+net: I.Network,s: String,+tx: String) -> IO(Request):
  do IO<Request>:
    valid : String <- L.sql(db,"SELECT json_type(?1)='object' AND NOT EXISTS(SELECT 1 FROM json_each(?1) WHERE type<>'text' OR key NOT IN " ++
      "('from','to','value','data','chainId','gas','gasPrice','nonce','maxFeePerGas','maxPriorityFeePerGas')) AND json_type(?1,'$.to') IS 'text'",[tx])
    L.check(String.eq(valid,"1"),"Expected a destination and supported transaction fields only")
    chain : String <- option(db,tx,"chainId",Pay.quantity(I.chain(net)))
    id : I.Octets <- Pay.number(chain)
    L.check(I.equal_bytes(id,I.chain(net)),"Wrong transaction chain ID")
    ignored(db,tx,["gas","gasPrice","nonce","maxFeePerGas","maxPriorityFeePerGas"])
    sender : String <- L.get(db,tx,"from")
    to : String <- L.get(db,tx,"to")
    _ : I.Octets <- checked_address(sender)
    target : I.Octets <- checked_address(to)
    value : String <- option(db,tx,"value","0x0")
    v : I.Octets <- Pay.number(value)
    +data : String <- option(db,tx,"data","0x")
    L.check(Nat.is_le(String.length(data),138n),"Oversized calldata")
    bytes : I.Octets <- Input.require(I.Octets,J.hex(data),"Invalid calldata")
    intent : C.Intent <- Input.require(C.Intent,C.normalize(C.Call{net,s,target,v,bytes}),"Expected a native send or a zero-value ERC-20 transfer or bounded approval")
    return Send{intent}

def ballot(+net: I.Network,s: String,text: String,contract: String,candidate: J.Candidate) -> IO(Request):
  J.Candidate{+doc,xs} = candidate
  do IO<Request>:
    checks(xs)
    +governor : I.Octets <- address(contract)
    +signer : I.Octets <- address(s)
    vote : V.Vote <- Input.require(V.Vote,V.decide(doc,net,governor,signer),"Expected a Governor ballot for this network and voter")
    return Ballot{text,governor,V.lines(net,governor,signer,vote),doc}

def parse(+db: U32,method: String,net: I.Network,s: String,+doc: String) -> IO(Request):
  match method:
    case "eth_sendTransaction":
      do IO<Request>:
        tx : String <- L.get(db,doc,"params.request.params[0]")
        transaction(db,net,s,tx)
    case "eth_signTypedData_v4":
      do IO<Request>:
        +text : String <- L.sql(db,"SELECT json_extract(?1,'$.params.request.params[1]') WHERE json_type(?1,'$.params.request.params[1]')='text'",[doc])
        candidate : J.Candidate <- Input.require(J.Candidate,J.parse(Json.utf8(text)),"Invalid typed data")
        claim : String <- L.get(db,text,"domain.verifyingContract")
        ballot(net,s,text,claim,candidate)
    case _: IO.die(Request,1,"Unsupported request method")
