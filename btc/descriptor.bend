import Base

def alphabet() -> String:
  "0123456789()[],'/*abcdefgh@:$%{}IJKLMNOPQRSTUVWXYZ&+-.;<=>?!^_|~ijklmnopqrstuvwxyzABCDEFGH`#\"\\ "

def index(s: String, +c: Char, +n: U32) -> U32:
  match s:
    case SNil{}:
      96
    case SCon{h, t}:
      Bool.pick(U32, Char.is_eq(c, h), n, index(t, c, U32.add(n, 1)))

# BIP380 uses a 40-bit register split into its high byte and low word.
type State is Data:
  State{hi: U32, lo: U32}

def mix(s: State, top: U32, +mask: U32, high: U32, low: U32) -> State:
  State{hi, lo} = s
  +bit = U32.is_eq(U32.and(top, mask), mask)
  State{U32.xor(hi, Bool.pick(U32, bit, high, 0)), U32.xor(lo, Bool.pick(U32, bit, low, 0))}

def push(s: State, v: U32) -> State:
  State{+hi, +lo} = s
  +top = (hi >> 3n : U32)
  a : State = State{(((hi .&. 7) << 5n) .|. (lo >> 27n) : U32), U32.xor((lo << 5n : U32), v)}
  b = mix(a, top, 1, 245, 3739556233)
  c = mix(b, top, 2, 169, 4257886994)
  d = mix(c, top, 4, 27, 2870010669)
  e = mix(d, top, 8, 55, 112289658)
  mix(e, top, 16, 100, 1298296829)

def expand(text: String, s: State, group: U32, count: U32) -> State:
  match text:
    case SNil{}:
      +a = s
      Bool.pick(State, U32.is_eq(count, 0), a, push(a, group))
    case SCon{h, t}:
      +v = index(alphabet(), h, 0)
      +a = push(s, U32.and(v, 31))
      +g = U32.add(U32.mul(group, 3), (v >> 5n : U32))
      +n = U32.add(count, 1)
      +full = U32.is_eq(n, 3)
      expand(t, Bool.pick(State, full, push(a, g), a), Bool.pick(U32, full, 0, g), Bool.pick(U32, full, 0, n))

def finish(n: Nat, s: State) -> State:
  match n:
    case 0n:
      s
    case 1n+k:
      finish(k, push(s, 0))

def render(n: Nat, +hi: U32, +lo: U32) -> String:
  match n:
    case 0n:
      ""
    case 1n+k:
      i = U32.to_nat((hi >> 3n : U32))
      symbol = String.take(String.drop("qpzry9x8gf2tvdw0s3jn54khce6mua7l", i), 1n)
      symbol ++ render(k, (((hi .&. 7) << 5n) .|. (lo >> 27n) : U32), (lo << 5n : U32))

def checksum(s: State) -> String:
  State{hi, lo} = s
  render(8n, hi, U32.xor(lo, 1))

def sum(+body: String) -> String:
  body ++ "#" ++ checksum(finish(8n, expand(body, State{0, 1}, 0, 0)))

def branch(prefix: String, number: String) -> String:
  sum(prefix ++ "/" ++ number ++ "/*)")

def prefix(tap: Bool, fingerprint: String, path: String, xpub: String) -> String:
  Bool.pick(String, tap, "tr([", "wpkh([") ++ fingerprint ++ String.drop(path, 1n) ++ "]" ++ xpub
