import Base
import ./approval.bend as A
import ./evm-auth.bend as Auth
import ./public.bend as Public
import ../bitcoin/tx.bend as Tx
import ../evm/intent.bend as I
import ../evm/wire.bend as Wire
import ../decoding.bend as D
import bend-kit-crypto@0.2.3.0/crypto.bend as Crypto
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def recover.words(n: U32, data: Array<U32>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./recover.c"
  import "./recover.js"

def digest(data: Bytes.Bytes) -> IO(I.Octets):
  Bytes.Bytes{n, a} = data
  do IO<I.Octets>:
    pair : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Crypto.digest.words("KECCAK-256", n, a))
    return Public.octets(pair)

def address(+mode: A.Mode, data: Bytes.Bytes) -> IO(String):
  Bytes.Bytes{n, a} = data
  do IO<String>:
    pair : U32 & Array<U32> <- A.checked(U32 & Array<U32>, mode, recover.words(n, a))
    hash : I.Octets <- digest(Tx.to_bytes(Public.octets(pair)))
    return "0x" ++ D.hex_encode(List.drop(&2, Nat, hash, 12n))

def pad(+xs: I.Octets, width: Nat) -> I.Octets:
  List.append(&2, Nat, List.replicate(Nat, Nat.sub(width, List.length(&2, Nat, xs)), 0n), xs)

def check(+mode: A.Mode, sender: String, +saved: String, +signed: String) -> IO(String):
  do IO<String>:
    A.check(mode, String.starts_with(signed, "0x") && Nat.is_le(String.length(signed), 518n), "Invalid signed envelope")
    +raw : I.Octets <- A.require(I.Octets, mode, D.hex(String.drop(signed, 2n)), "Invalid hex")
    +grant : Bool = String.starts_with(saved, "approve:0x")
    +token : Bool = String.starts_with(saved, "erc20:0x")
    A.check(mode, grant || token || String.starts_with(saved,"0x"), "Invalid saved EVM plan")
    offset : Nat = Bool.pick(Nat, grant, 10n, Bool.pick(Nat, token, 8n, 2n))
    +unsigned : I.Octets <- A.require(I.Octets, mode, D.hex(String.drop(saved, offset)), "Invalid saved plan")
    +payload : I.Octets <- A.accepted(I.Octets, mode, I.body(unsigned))
    body : I.Octets <- A.accepted(I.Octets, mode, I.body(raw))
    +sig : I.Octets = List.drop(&2, Nat, body, List.length(&2, Nat, payload))
    +v : I.Field <- A.accepted(I.Field, mode, I.integer(sig, 1n))
    +r : I.Field <- A.accepted(I.Field, mode, I.integer(I.rest(v), 32n))
    +s : I.Field <- A.accepted(I.Field, mode, I.integer(I.rest(r), 32n))
    half : I.Octets <- A.require(I.Octets, mode, D.hex("7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0"), "Invalid curve order")
    A.check(mode, I.ordered(I.bytes(s), half) && I.equal_bytes(I.rest(s), []) && I.ordered(I.bytes(v), [1n]), "Noncanonical EVM signature")
    hash : I.Octets <- digest(Tx.to_bytes(unsigned))
    compact : I.Octets = List.append(&2, Nat, pad(I.bytes(r), 32n), List.append(&2, Nat, pad(I.bytes(s), 32n), pad(I.bytes(v), 1n)))
    recovered : String <- address(mode, Tx.to_bytes(List.append(&2, Nat, hash, compact)))
    A.check(mode, Auth.authorize(sender, recovered, payload, sig, raw), "Wrong signer or modified EVM payment")
    txid : I.Octets <- digest(Tx.to_bytes(raw))
    return "0x" ++ D.hex_encode(txid)
