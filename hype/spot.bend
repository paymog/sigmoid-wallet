import Base
import ../input.bend as Input
import ../keys.bend as Keys
import ../policy.bend as Policy
import ../approval.bend as Approval
import bend-kit-json@0.7.3.2/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-int@0.2.0.0/int.bend as Int

# Hyperliquid testnet /info spotMeta: HYPE, weiDecimals 8, token index 1105.
def token() -> String:
  "HYPE:0x7317beb7cceed72ef0b346074cc8e7ab"

type Field is Data:
  Field{name: String, value: String}

def string_field(v: Json.Val) -> Maybe<&2, String>:
  match v:
    case Json.Str{s}:
      Some{Bytes.to_string(s)}
    case _:
      None{}

def number_field(v: Json.Val) -> Maybe<&2, String>:
  match v:
    case Json.Num{s}:
      Some{Bytes.to_string(s)}
    case _:
      None{}

def scalar(is_time: Bool, v: Json.Val) -> Maybe<&2, String>:
  match is_time:
    case True{}:
      number_field(v)
    case False{}:
      string_field(v)

def fields(xs: List<&1, Bytes.Bytes & Json.Val>) -> Maybe<&2, List<&2, Field>>:
  match xs:
    case Nil{}:
      Some{[]}
    case (k, v) <> tail:
      do Maybe<&2, List<&2, Field>>:
        +name : String = Bytes.to_string(k)
        value : String <- scalar(String.eq(name, "time"), v)
        rest : List<&2, Field> <- fields(tail)
        return Field{name, value} <> rest

def lookup(xs: List<&2, Field>, +name: String) -> Maybe<&2, String>:
  match xs:
    case Nil{}:
      None{}
    case Field{k, v} <> tail:
      Bool.pick(Maybe<&2, String>, String.eq(k, name), Some{v}, lookup(tail, name))

def field(xs: List<&2, Field>, +name: String) -> IO(String):
  Input.require(String, lookup(xs, name), "Missing spotSend field: " ++ name)

# Requiring all seven fields rejects duplicates and unknown keys in a seven-entry object.
def action(root: Maybe<&1, Json.Val>) -> IO(List<&2, Field>):
  match root:
    case Some{Json.Obj{a <> b <> c <> d <> e <> f <> g <> Nil{}}}:
      Input.require(List<&2, Field>, fields([a, b, c, d, e, f, g]), "Invalid spotSend field type")
    case _:
      IO.die(List<&2, Field>, 1, "Expected a seven-field spotSend JSON object")

def digits(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, t}:
      Bool.and(U32.is_lt(U32.sub(c, 48), 10), digits(t))

def amount_parts(+whole: String, +frac: String, has_frac: Bool) -> IO(Unit):
  do IO<Unit>:
    +places : Nat = String.length(frac)
    Input.check(Bool.not(String.is_empty(whole)), "Missing whole part of HYPE amount")
    Input.check(Bool.or(String.eq(whole, "0"), Bool.not(String.starts_with(whole, "0"))), "Leading zero in HYPE amount")
    Input.check(Bool.and(Nat.is_le(places, 8n), Bool.or(Bool.not(has_frac), Nat.is_gt(places, 0n))), "Expected one to eight HYPE decimal places")
    Input.check(Bool.and(digits(whole), digits(frac)), "Expected a plain decimal HYPE amount")
    +units : Int.U64 <- Input.require(Int.U64, Int.U64.read(whole ++ frac ++ String.repeat("0", Nat.sub(8n, places))), "HYPE amount out of range")
    Input.check(Bool.not(Int.U64.is_zero(units)), "HYPE amount must be positive")

def amount_check(parts: List<&2, String>) -> IO(Unit):
  match parts:
    case [whole]:
      amount_parts(whole, "", False{})
    case [whole, frac]:
      amount_parts(whole, frac, True{})
    case _:
      IO.die(Unit, 1, "Expected a plain decimal HYPE amount")

def ascii(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      []
    case SCon{Chr{c}, t}:
      U32.to_nat(c) <> ascii(t)

def hash(s: String) -> IO(List<&2, Nat>):
  Keys.keccak(ascii(s))

def uint_bytes(+n: Nat, +v: Int.U64) -> List<&2, Nat>:
  match n:
    case 0n:
      []
    case 1n+p:
      hi : Int.U64 = Int.U64.shr(v, Nat.mul(p, 8n))
      U32.to_nat(U32.and(Int.U64.to_u32(hi), 255)) <> uint_bytes(p, v)

def uint_word(v: Int.U64) -> List<&2, Nat>:
  List.append(&2, Nat, List.replicate(Nat, 24n, 0n), uint_bytes(8n, v))

def digest(dest: String, amount: String, time: Int.U64) -> IO(List<&2, Nat>):
  do IO<List<&2, Nat>>:
    t : List<&2, Nat> <- hash("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)")
    n : List<&2, Nat> <- hash("HyperliquidSignTransaction")
    v : List<&2, Nat> <- hash("1")
    cid : List<&2, Nat> = uint_word(Int.U64.from_u32(421614))
    zero : List<&2, Nat> = List.replicate(Nat, 32n, 0n)
    domain : List<&2, Nat> <- Keys.keccak(List.concat(&2, Nat, [t, n, v, cid, zero]))
    kind : List<&2, Nat> <- hash("HyperliquidTransaction:SpotSend(string hyperliquidChain,string destination,string token,string amount,uint64 time)")
    chain : List<&2, Nat> <- hash("Testnet")
    to : List<&2, Nat> <- hash(dest)
    asset : List<&2, Nat> <- hash(token())
    qty : List<&2, Nat> <- hash(amount)
    message : List<&2, Nat> <- Keys.keccak(List.concat(&2, Nat, [kind, chain, to, asset, qty, uint_word(time)]))
    Keys.keccak(List.concat(&2, Nat, [[25n, 1n], domain, message]))

def trim_hex(s: String) -> String:
  match s:
    case SNil{}:
      "0"
    case SCon{'0', t}:
      trim_hex(t)
    case _:
      s

def encode_request(dest: String, amount: String, +time: String, +sig: List<&2, Nat>) -> IO(String):
  do IO<String>:
    Input.check(Nat.is_eq(List.length(&2, Nat, sig), 65n), "Invalid recoverable signature length")
    +j : Nat <- Input.require(Nat, List.get(&2, Nat, sig, 64n), "Missing signature parity")
    Input.check(Nat.is_le(j, 1n), "Invalid signature parity")
    r : String = trim_hex(Keys.hex(List.take(&2, Nat, sig, 32n)))
    s : String = trim_hex(Keys.hex(List.take(&2, Nat, List.drop(&2, Nat, sig, 32n), 32n)))
    return "{\"action\":{\"type\":\"spotSend\",\"hyperliquidChain\":\"Testnet\",\"signatureChainId\":\"0x66eee\",\"token\":" ++ String.quote(token()) ++ ",\"destination\":" ++ String.quote(dest) ++ ",\"amount\":" ++ String.quote(amount) ++ ",\"time\":" ++ time ++ "},\"nonce\":" ++ time ++ ",\"signature\":{\"r\":\"0x" ++ r ++ "\",\"s\":\"0x" ++ s ++ "\",\"v\":" ++ Nat.show(Nat.add(j, 27n)) ++ "}}"

def submit(key: List<&2, Nat>, +dest: String, +amount: String, time: String, nonce: Int.U64) -> IO(Unit):
  do IO<Unit>:
    h : List<&2, Nat> <- digest(dest, amount, nonce)
    sig : List<&2, Nat> <- Keys.recoverable(key, h)
    output : String <- encode_request(dest, amount, time, sig)
    IO.print(output)

def sign(mode: Policy.Mode, signer: String, key: List<&2, Nat>, +text: String) -> IO(Unit):
  do IO<Unit>:
    Input.check(Nat.is_le(String.length(text), 4096n), "spotSend JSON exceeds 4096 characters")
    Input.check(Approval.ascii(text), "Expected ASCII spotSend JSON")
    +xs : List<&2, Field> <- action(Json.parse.strict.bytes(Bytes.from_string(text), 1))
    kind : String <- field(xs, "type")
    Input.check(String.eq(kind, "spotSend"), "Expected spotSend action")
    chain : String <- field(xs, "hyperliquidChain")
    Input.check(String.eq(chain, "Testnet"), "Expected HyperCore Testnet action")
    cid : String <- field(xs, "signatureChainId")
    Input.check(String.eq(cid, "0x66eee"), "Expected signatureChainId 0x66eee")
    asset : String <- field(xs, "token")
    Input.check(String.eq(asset, token()), "Expected the HyperCore testnet HYPE token")
    +dest : String <- field(xs, "destination")
    Input.check(Bool.and(Nat.is_eq(String.length(dest), 42n), String.starts_with(dest, "0x")), "Invalid spotSend destination")
    address : List<&2, Nat> <- Keys.unhex(String.drop(dest, 2n))
    Input.check(String.eq(dest, "0x" ++ Keys.hex(address)), "Expected a lowercase hexadecimal destination")
    +amount : String <- field(xs, "amount")
    amount_check(String.split(amount, '.'))
    +time : String <- field(xs, "time")
    Input.check(digits(time), "Expected a positive integer timestamp in milliseconds")
    +nonce : Int.U64 <- Input.require(Int.U64, Int.U64.read(time), "spotSend time out of range")
    Input.check(Bool.not(Int.U64.is_zero(nonce)), "spotSend time must be positive")
    IO.print_err("HyperCore Testnet: send " ++ amount ++ " HYPE to " ++ dest ++ "  nonce: " ++ time)
    Approval.authorize(mode, "hypercore:testnet:spotSend", signer, text, u => submit(key, dest, amount, time, nonce))
