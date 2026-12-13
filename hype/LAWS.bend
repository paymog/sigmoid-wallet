import Base
import ./intent.bend as Intent
import bend-kit-int@0.2.0.0/int.bend as Int

def accepted(result: Result<&1, &1, U32 & String, Intent.Action>) -> Maybe<&2, Intent.Action>:
  match result:
    case Done{a}:
      Some{a}
    case Fail{_}:
      None{}

def action_spec(parsed: Maybe<&2, Int.U64>, dest: String, amount: String) -> Maybe<&2, Intent.Action>:
  match parsed:
    case None{}:
      None{}
    case Some{+time}:
      Bool.pick(Maybe<&2, Intent.Action>, Int.U64.is_zero(time), None{}, Some{Intent.SpotSend{dest, amount, time}})

type Transcript is Data:
  Exchange{display: String, digest_input: Intent.Preimage, json: String}

def observe(result: Maybe<&2, Intent.Action>, r: String, s: String, v: Nat) -> Maybe<&2, Transcript>:
  match result:
    case None{}:
      None{}
    case Some{+a}:
      Some{Exchange{Intent.review(a), Intent.signing(a), Intent.request(a, r, s, v)}}

# EIP-712 encodes uint64 as a left-zero-padded, big-endian 256-bit word.
def octet(+time: Int.U64, offset: Nat) -> Nat:
  U32.to_nat(U32.and(Int.U64.to_u32(Int.U64.shr(time, offset)), 255))

def timestamp_word(+time: Int.U64) -> List<&2, Nat>:
  List.append(&2, Nat, List.replicate(Nat, 24n, 0n),
    [octet(time, 56n), octet(time, 48n), octet(time, 40n), octet(time, 32n),
     octet(time, 24n), octet(time, 16n), octet(time, 8n), octet(time, 0n)])

def codepoints(s: String) -> List<&2, Nat>:
  match s:
    case SNil{}:
      []
    case SCon{Chr{c}, rest}:
      U32.to_nat(c) <> codepoints(rest)

def hashed(s: String, tail: Intent.Preimage) -> Intent.Preimage:
  Intent.Hashed{Intent.Raw{codepoints(s), Intent.End{}}, tail}

# The domain uses Arbitrum Sepolia (0x066eee) and the zero verifying contract.
def domain_spec() -> Intent.Preimage:
  hashed("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)",
    hashed("HyperliquidSignTransaction", hashed("1",
      Intent.Raw{List.append(&2, Nat, List.replicate(Nat, 29n, 0n), [6n, 110n, 238n]),
        Intent.Raw{List.replicate(Nat, 32n, 0n), Intent.End{}}})))

def message_words(dest: List<&2, Nat>, amount: List<&2, Nat>, time: Int.U64) -> Intent.Preimage:
  hashed("HyperliquidTransaction:SpotSend(string hyperliquidChain,string destination,string token,string amount,uint64 time)",
    hashed("Testnet",
      Intent.Hashed{Intent.Raw{dest, Intent.End{}},
        hashed("HYPE:0x7317beb7cceed72ef0b346074cc8e7ab",
          Intent.Hashed{Intent.Raw{amount, Intent.End{}}, Intent.Raw{timestamp_word(time), Intent.End{}}})}))

def signed_spec(message: Intent.Preimage) -> Intent.Preimage:
  Intent.Raw{[25n, 1n], Intent.Hashed{domain_spec(), Intent.Hashed{message, Intent.End{}}}}

def display_spec(dest: String, amount: String, time: Int.U64) -> String:
  "HyperCore Testnet: send " ++ amount ++ " HYPE to " ++ dest ++ "  nonce: " ++ Int.U64.show_radix(10, time)

def exchange_spec(dest: String, amount: String, +time: Int.U64, r: String, s: String, v: Nat) -> String:
  "{\"action\":{\"type\":\"spotSend\",\"hyperliquidChain\":\"Testnet\",\"signatureChainId\":\"0x66eee\",\"token\":\"HYPE:0x7317beb7cceed72ef0b346074cc8e7ab\",\"destination\":" ++ String.quote(dest) ++ ",\"amount\":" ++ String.quote(amount) ++ ",\"time\":" ++ Int.U64.show_radix(10, time) ++ "},\"nonce\":" ++ Int.U64.show_radix(10, time) ++ ",\"signature\":{\"r\":\"0x" ++ r ++ "\",\"s\":\"0x" ++ s ++ "\",\"v\":" ++ Nat.show(v) ++ "}}"

def expected(result: Maybe<&2, Intent.Action>, r: String, s: String, v: Nat) -> Maybe<&2, Transcript>:
  match result:
    case None{}:
      None{}
    case Some{Intent.SpotSend{+dest, +amount, +time}}:
      Some{Exchange{display_spec(dest, amount, time),
        signed_spec(message_words(codepoints(dest), codepoints(amount), time)),
        exchange_spec(dest, amount, time, r, s, v)}}

# The JSON parser checks the fixed fields and scalar syntax before this boundary.
law spot_send_agreement:
  for +dest: String
  for +amount: String
  for +time: String
  for +r: String
  for +s: String
  for +v: Nat
  {observe(accepted(Intent.from_wire(dest, amount, time)), r, s, v) ==
    expected(action_spec(Int.U64.read_radix(10, time), dest, amount), r, s, v) : Maybe<&2, Transcript>}
