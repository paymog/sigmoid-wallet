import Base
import ./intent.bend as I
import ./wire.bend as W
import ./encode.bend as E
import ./policy.bend as Policy
import ./review-field.bend as F
import ./uniswap.bend as U
import ../amount.bend as Amount
import ../decoding.bend as D
import ../spend/facts.bend as Spend
import ../spend/rules.bend as R

type Terms is Data:
  Terms{nonce: I.Octets, tip: I.Octets, cap: I.Octets, gas: I.Octets, token_in: I.Octets, token_out: I.Octets,
        tier: I.Octets, deadline: I.Octets, amount: I.Octets, minimum: I.Octets}

type Swap is Data:
  Swap{terms: Terms, fee: Word(256n)}

def Decision() -> Data:
  Maybe<&2, Swap>

def join(a: I.Octets, b: I.Octets) -> I.Octets:
  List.append(&2, Nat, a, b)

def address(x: I.Octets, rest: I.Octets) -> I.Octets:
  join(List.replicate(Nat, 12n, 0n), join(x, rest))

def call(s: I.Octets, a: I.Octets, b: I.Octets, tier: I.Octets, deadline: I.Octets, amount: I.Octets, minimum: I.Octets) -> I.Octets:
  end = join(deadline, join(amount, join(minimum, List.replicate(Nat, 32n, 0n))))
  65n <> 75n <> 243n <> 137n <> address(a, address(b, join(tier, address(s, end))))

def fields(s: I.Octets, p: Terms) -> I.Octets:
  Terms{n, t, c, g, a, b, f, d, x, y} = p
  data = call(s, a, b, f, d, x, y)
  tail : I.Octets = 128n <> 185n <> 1n <> 4n <> join(data, [192n])
  1n <> E.int_then(n, E.int_then(t, E.int_then(c, E.int_then(g, E.addr_then(U.destination(), tail)))))

# Both lists have two length bytes: 293..371 unsigned, at most 438 signed.
def packet(+xs: I.Octets) -> I.Octets:
  2n <> 249n <> 1n <> Nat.sub(List.length(&2, Nat, xs), 256n) <> xs

def raw(s: I.Octets, p: Terms) -> I.Octets:
  packet(fields(s, p))

def signed(s: I.Octets, swap: Swap, sig: I.Octets) -> I.Octets:
  Swap{p, _} = swap
  packet(join(fields(s, p), sig))

# Extract candidates only. The byte comparison below checks every skipped field.
def split(+xs: I.Octets, +n: Nat) -> I.Field:
  I.Field{List.take(&2, Nat, xs, n), List.drop(&2, Nat, xs, n)}

def tagged(small: Bool, tag: Nat, rest: I.Octets) -> I.Field:
  match small:
    case True{}: I.Field{[tag], rest}
    case False{}: split(rest, Nat.sub(tag, 128n))

def scalar(xs: I.Octets) -> I.Field:
  match xs:
    case Nil{}: I.Field{[], []}
    case +tag <> rest: tagged(Nat.is_lt(tag, 128n), tag, rest)

def candidate(raw: I.Octets) -> Terms:
  +n = scalar(List.drop(&2, Nat, raw, 5n))
  +t = scalar(I.rest(n))
  +c = scalar(I.rest(t))
  +g = scalar(I.rest(c))
  +a = split(List.drop(&2, Nat, I.rest(g), 41n), 20n)
  +b = split(List.drop(&2, Nat, I.rest(a), 12n), 20n)
  +f = split(I.rest(b), 32n)
  +d = split(List.drop(&2, Nat, I.rest(f), 32n), 32n)
  +x = split(I.rest(d), 32n)
  Terms{I.bytes(n), I.bytes(t), I.bytes(c), I.bytes(g), I.bytes(a), I.bytes(b), I.bytes(f), I.bytes(d), I.bytes(x), List.take(&2, Nat, I.rest(x), 32n)}

def integer(+xs: I.Octets, width: Nat) -> Bool:
  +word = F.pad(xs)
  Nat.is_le(List.length(&2, Nat, xs), width) && (F.sized(word, 32n) && I.equal_bytes(W.trim_zero(word), xs))

def fees(+n: I.Octets, +t: I.Octets, +c: I.Octets, +g: I.Octets) -> Bool:
  sizes = (integer(n, 8n) && integer(t, 32n)) && (integer(c, 32n) && integer(g, 8n))
  sizes && (I.ordered(n, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]) && (I.ordered(t, c) && I.ordered([82n, 8n], g)))

def token(+x: I.Octets) -> Bool:
  F.sized(x, 20n) && (Bool.not(I.equal_bytes(x, List.replicate(Nat, 20n, 0n))) && F.decoded(x, D.hex(D.hex_encode(x))))

def pair(+s: I.Octets, +a: I.Octets, +b: I.Octets) -> Bool:
  (token(a) && token(b)) && (Bool.not(I.equal_bytes(a, b)) && (F.sized(s, 20n) && Bool.not(I.equal_bytes(s, List.replicate(Nat, 20n, 0n)))))

def tier(+x: I.Octets) -> Bool:
  I.equal_bytes(x, F.pad([100n])) || I.equal_bytes(x, F.pad([1n, 244n])) || I.equal_bytes(x, F.pad([11n, 184n])) || I.equal_bytes(x, F.pad([39n, 16n]))

def amounts(+f: I.Octets, +d: I.Octets, +x: I.Octets, +y: I.Octets) -> Bool:
  sizes = (F.sized(f, 32n) && F.sized(d, 32n)) && (F.sized(x, 32n) && F.sized(y, 32n))
  +zero = List.replicate(Nat, 32n, 0n)
  sizes && ((tier(f) && I.equal_bytes(List.take(&2, Nat, d, 28n), List.replicate(Nat, 28n, 0n))) && (Bool.not(I.equal_bytes(x, zero)) && Bool.not(I.equal_bytes(y, zero))))

def valid(s: I.Octets, p: Terms) -> Bool:
  Terms{n, t, c, g, a, b, f, d, x, y} = p
  fees(n, t, c, g) && (pair(s, a, b) && amounts(f, d, x, y))

def cost(p: Terms) -> Maybe<&2, Word(256n)>:
  Terms{_, _, c, g, _, _, _, _, _, _} = p
  Policy.cost(g, c)

def accept(ok: Bool, +p: Terms) -> Decision:
  match ok:
    case False{}: None{}
    case True{}: Maybe.map(&2, Word(256n), Swap, fee => Swap{p, fee}, cost(p))

def check(bytes: I.Octets, +s: I.Octets, +p: Terms) -> Decision:
  accept(valid(s, p) && I.equal_bytes(bytes, raw(s, p)), p)

def decide(+bytes: I.Octets, net: I.Network, s: I.Octets) -> Decision:
  match net:
    case I.Ethereum{}: check(bytes, s, candidate(bytes))
    case _: None{}

def saved(domain: String, signer: String, +text: String) -> Decision:
  do Maybe<&2, Swap>:
    net : I.Network <- I.lookup(domain)
    owner : I.Octets <- D.hex(String.drop(signer,2n))
    bytes : I.Octets <- Bool.pick(Unit -> Maybe<&2,I.Octets>, Nat.is_le(String.length(text),757n) && String.starts_with(text,"swap:0x"), _ => D.hex(String.drop(text,7n)), _ => None{})(Unit{})
    decide(bytes,net,owner)

def facts(signer: String, swap: Swap) -> Spend.Facts:
  Swap{Terms{_, _, _, _, a, _, _, _, x, _}, fee} = swap
  Spend.Facts{"evm:1", signer, R.Transfer{}, "evm:1:erc20:" ++ D.hex_encode(a), [Spend.Payment{U.router(), Policy.units(x)}], fee}

def two(+x: U32) -> String:
  Bool.pick(String, U32.is_lt(x, 10), "0", "") ++ U32.show(x)

def seconds(xs: I.Octets, acc: U32) -> U32:
  match xs:
    case Nil{}: acc
    case b <> rest: seconds(rest, (acc * 256 + U32.from_nat(b) : U32))

# Civil date from days (Hinnant), using March-based years in a 400-year era.
def utc(+time: U32) -> String:
  +days = (time / 86400 + 719468 : U32)
  +day = (days % 146097 : U32)
  +year = ((day - day / 1460 + day / 36524 - day / 146096) / 365 : U32)
  +ordinal = (day - (365 * year + year / 4 - year / 100) : U32)
  +m = ((5 * ordinal + 2) / 153 : U32)
  +jan_feb = U32.is_ge(m, 10)
  y = (days / 146097 * 400 + year + Bool.pick(U32, jan_feb, 1, 0) : U32)
  month = Bool.pick(U32, jan_feb, (m - 9 : U32), (m + 3 : U32))
  date = (ordinal - (153 * m + 2) / 5 + 1 : U32)
  U32.show(y) ++ "-" ++ two(month) ++ "-" ++ two(date) ++ " " ++ two((time / 3600 % 24 : U32)) ++ ":" ++ two((time / 60 % 60 : U32)) ++ ":" ++ two((time % 60 : U32)) ++ " UTC"

def lines(s: I.Octets, p: Terms) -> List<&2, String>:
  Terms{n, t, c, g, a, b, f, +d, x, y} = p
  ["Action: Uniswap v3 exact-input swap", "Network: Ethereum Mainnet chain ID: 1", "Router: " ++ U.router(),
   "Token sent: 0x" ++ D.hex_encode(a), "Exact input (base units): " ++ Amount.decimal(x),
   "Token received: 0x" ++ D.hex_encode(b), "Minimum output (base units): " ++ Amount.decimal(y),
   "Pool fee (per million): " ++ Amount.decimal(f), "Recipient: your account 0x" ++ D.hex_encode(s),
   "Deadline (Unix seconds): " ++ Amount.decimal(d), "Deadline: " ++ utc(seconds(d, 0)),
   "Nonce: " ++ Amount.decimal(F.pad(n)), "Gas limit: " ++ Amount.decimal(F.pad(g)),
   "Max priority fee (wei/gas): " ++ Amount.decimal(F.pad(t)), "Max fee (wei/gas): " ++ Amount.decimal(F.pad(c)),
   "Sigmoid does not know these tokens or whether the price is fair.",
   "Check the deadline. The signer has no trusted clock. After the deadline the swap fails."]

def review(signer: String, +s: I.Octets, +swap: Swap) -> Policy.Accepted<Swap>:
  Swap{+p, _} = swap
  Policy.Accepted{swap, I.scope(I.Ethereum{}) ++ ":swap", lines(s, p), raw(s, p), facts(signer, swap)}
