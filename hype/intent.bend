import Base
import bend-kit-int@0.2.0.0/int.bend as Int

type Action is Data:
  SpotSend{mainnet: Bool, destination: String, amount: String, time: Int.U64}

def positive_time(zero: Bool, mainnet: Bool, dest: String, amount: String, time: Int.U64) -> Result<&1, &1, U32 & String, Action>:
  match zero:
    case True{}:
      Fail{(1, "spotSend time must be positive")}
    case False{}:
      Done{SpotSend{mainnet, dest, amount, time}}

def checked_time(parsed: Maybe<&2, Int.U64>, mainnet: Bool, dest: String, amount: String) -> Result<&1, &1, U32 & String, Action>:
  match parsed:
    case None{}:
      Fail{(1, "spotSend time out of range")}
    case Some{+time}:
      positive_time(Int.U64.is_zero(time), mainnet, dest, amount, time)

def from_wire(mainnet: Bool, dest: String, amount: String, time: String) -> Result<&1, &1, U32 & String, Action>:
  checked_time(Int.U64.read(time), mainnet, dest, amount)

def chain(mainnet: Bool) -> String:
  match mainnet:
    case True{}:
      "Mainnet"
    case False{}:
      "Testnet"

def action_kind() -> String:
  "spotSend"

# The official SDK uses the same EIP-712 chain ID on both HyperCore networks.
def signature_chain() -> Int.U64:
  Int.U64.from_u32(421614)

def chain_id() -> String:
  "0x" ++ Int.U64.show_radix(16, signature_chain())

def token(mainnet: Bool) -> String:
  match mainnet:
    case True{}:
      "HYPE:0x0d01dc56dcaaca66ad901c959b4011ec"
    case False{}:
      "HYPE:0x7317beb7cceed72ef0b346074cc8e7ab"

def network_scope(mainnet: Bool) -> String:
  match mainnet:
    case True{}:
      "hypercore:mainnet:spotSend"
    case False{}:
      "hypercore:testnet:spotSend"

def scope(a: Action) -> String:
  SpotSend{mainnet, _, _, _} = a
  network_scope(mainnet)

def review(a: Action) -> String:
  match a:
    case SpotSend{+mainnet, dest, amount, time}:
      "HyperCore " ++ chain(mainnet) ++ ": send " ++ amount ++ " HYPE to " ++ dest ++ "  nonce: " ++ Int.U64.show(time) ++
      "\nEIP-712 signature chain ID: " ++ chain_id() ++ "\nToken: " ++ token(mainnet)

def action_json(a: Action, suffix: String) -> String:
  SpotSend{+mainnet, dest, amount, time} = a
  "{\"type\":" ++ String.quote(action_kind()) ++ ",\"hyperliquidChain\":" ++ String.quote(chain(mainnet)) ++ ",\"signatureChainId\":" ++ String.quote(chain_id()) ++ ",\"token\":" ++ String.quote(token(mainnet)) ++ ",\"destination\":" ++ String.quote(dest) ++ ",\"amount\":" ++ String.quote(amount) ++ ",\"time\":" ++ Int.U64.show(time) ++ "}" ++ suffix

def unsigned(a: Action) -> String:
  action_json(a, "")

def request(+a: Action, r: String, s: String, v: Nat) -> String:
  SpotSend{_, _, _, time} = a
  "{\"action\":" ++ action_json(a, ",\"nonce\":" ++ Int.U64.show(time) ++ ",\"signature\":{\"r\":\"0x" ++ r ++ "\",\"s\":\"0x" ++ s ++ "\",\"v\":" ++ Nat.show(v) ++ "}}")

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
        Raw{uint_word(signature_chain()),
          Raw{List.replicate(Nat, 32n, 0n), End{}}})))

def message(a: Action) -> Preimage:
  match a:
    case SpotSend{+mainnet, dest, amount, time}:
      text_hash("HyperliquidTransaction:SpotSend(string hyperliquidChain,string destination,string token,string amount,uint64 time)",
        text_hash(chain(mainnet),
          text_hash(dest,
            text_hash(token(mainnet),
              text_hash(amount,
                Raw{uint_word(time), End{}})))))

def signing(a: Action) -> Preimage:
  Raw{[25n, 1n], Hashed{domain(), Hashed{message(a), End{}}}}

def exchange(-A: Type, a: Action, parts: Preimage, provider: Preimage -> (String -> String -> Nat -> A) -> A, emit: String -> A) -> A:
  provider(parts, r => s => v => emit(request(a, r, s, v)))
