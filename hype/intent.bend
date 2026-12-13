import Base
import bend-kit-int@0.2.0.0/int.bend as Int

type Action is Data:
  SpotSend{destination: String, amount: String, time: Int.U64}

def positive_time(zero: Bool, dest: String, amount: String, time: Int.U64) -> Result<&1, &1, U32 & String, Action>:
  match zero:
    case True{}:
      Fail{(1, "spotSend time must be positive")}
    case False{}:
      Done{SpotSend{dest, amount, time}}

def checked_time(parsed: Maybe<&2, Int.U64>, dest: String, amount: String) -> Result<&1, &1, U32 & String, Action>:
  match parsed:
    case None{}:
      Fail{(1, "spotSend time out of range")}
    case Some{+time}:
      positive_time(Int.U64.is_zero(time), dest, amount, time)

def from_wire(dest: String, amount: String, time: String) -> Result<&1, &1, U32 & String, Action>:
  checked_time(Int.U64.read(time), dest, amount)

def chain() -> String:
  "Testnet"

def action_kind() -> String:
  "spotSend"

def chain_id() -> String:
  "0x66eee"

# Hyperliquid testnet spotMeta: HYPE, weiDecimals 8, token index 1105.
def token() -> String:
  "HYPE:0x7317beb7cceed72ef0b346074cc8e7ab"

def review(a: Action) -> String:
  match a:
    case SpotSend{dest, amount, time}:
      "HyperCore " ++ chain() ++ ": send " ++ amount ++ " HYPE to " ++ dest ++ "  nonce: " ++ Int.U64.show(time)

def request(a: Action, r: String, s: String, v: Nat) -> String:
  match a:
    case SpotSend{dest, amount, time}:
      +epoch = Int.U64.show(time)
      "{\"action\":{\"type\":" ++ String.quote(action_kind()) ++ ",\"hyperliquidChain\":" ++ String.quote(chain()) ++ ",\"signatureChainId\":" ++ String.quote(chain_id()) ++ ",\"token\":" ++ String.quote(token()) ++ ",\"destination\":" ++ String.quote(dest) ++ ",\"amount\":" ++ String.quote(amount) ++ ",\"time\":" ++ epoch ++ "},\"nonce\":" ++ epoch ++ ",\"signature\":{\"r\":\"0x" ++ r ++ "\",\"s\":\"0x" ++ s ++ "\",\"v\":" ++ Nat.show(v) ++ "}}"

def ascii(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      []
    case SCon{Chr{c}, t}:
      U32.to_nat(c) <> ascii(t)

def uint_bytes(+n: Nat, +v: Int.U64) -> List<&2, Nat>:
  match n:
    case 0n:
      []
    case 1n+p:
      hi : Int.U64 = Int.U64.shr(v, Nat.mul(p, 8n))
      U32.to_nat(U32.and(Int.U64.to_u32(hi), 255)) <> uint_bytes(p, v)

def uint_word(v: Int.U64) -> List<&2, Nat>:
  List.append(&2, Nat, List.replicate(Nat, 24n, 0n), uint_bytes(8n, v))

# Each Hashed segment supplies the Keccak-256 of its input to the enclosing preimage.
type Preimage is Data:
  End{}
  Raw{bytes: List<&2, Nat>, rest: Preimage}
  Hashed{input: Preimage, rest: Preimage}

def text_hash(s: String, rest: Preimage) -> Preimage:
  Hashed{Raw{ascii(s), End{}}, rest}

def domain() -> Preimage:
  text_hash("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)",
    text_hash("HyperliquidSignTransaction",
      text_hash("1",
        Raw{uint_word(Int.U64.from_u32(421614)),
          Raw{List.replicate(Nat, 32n, 0n), End{}}})))

def message(a: Action) -> Preimage:
  match a:
    case SpotSend{dest, amount, time}:
      text_hash("HyperliquidTransaction:SpotSend(string hyperliquidChain,string destination,string token,string amount,uint64 time)",
        text_hash(chain(),
          text_hash(dest,
            text_hash(token(),
              text_hash(amount,
                Raw{uint_word(time), End{}})))))

def signing(a: Action) -> Preimage:
  Raw{[25n, 1n], Hashed{domain(), Hashed{message(a), End{}}}}
