import Base
import ./abi.bend as ABI
import ../decoding.bend as D
import ../evm/intent.bend as I
import ../evm/vault.bend as V

type Pins is Data:
  Pins{owner: I.Octets, vault: I.Octets, asset: I.Octets, preview: I.Octets}

type Saved is Data:
  Saved{pins: Pins, request: V.Request}

def metadata() -> String:
  "(SELECT vault||asset||preview||direction FROM vault_plans WHERE plan=e.original)"

def action(redeem: Bool) -> String: Bool.pick(String,redeem,"redeem","deposit")

def address(xs: I.Octets) -> String: "0x" ++ D.hex_encode(xs)

def calldata(+redeem: Bool, owner: I.Octets, x: I.Octets) -> I.Octets:
  List.take(&2,Nat,List.drop(&2,Nat,V.call(redeem,owner,x),1n),Bool.pick(Nat,redeem,100n,68n))

def direction(request: V.Request) -> String:
  V.Request{V.Terms{_,_,_,_,redeem,_},_} = request
  action(redeem)

def saved(domain: String, signer: String, +text: String, +meta: String) -> Maybe<&2,Saved>:
  do Maybe<&2,Saved>:
    net : I.Network <- I.lookup(domain)
    +owner : I.Octets <- D.hex(String.drop(signer,2n))
    +v : I.Octets <- D.hex(String.take(String.drop(meta,2n),40n))
    +a : I.Octets <- D.hex(String.take(String.drop(meta,44n),40n))
    +estimate : I.Octets <- ABI.decode(String.take(String.drop(meta,84n),66n))
    bytes : I.Octets <- Bool.pick(Unit -> Maybe<&2,I.Octets>, Nat.is_le(String.length(text),440n) && String.starts_with(text,"vault:0x"), _ => D.hex(String.drop(text,8n)), _ => None{})(Unit{})
    +request : V.Request <- V.decide(bytes,net,owner,v,a)
    +expected : String = address(v) ++ address(a) ++ address(estimate) ++ direction(request)
    Bool.pick(Maybe<&2,Saved>,String.eq(meta,expected),Some{Saved{Pins{owner,v,a,estimate},request}},None{})
