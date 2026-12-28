import Base
import ./typed.bend as T
import ./typed-schema.bend as S
import ./intent.bend as I
import ../decoding.bend as D
import ../amount.bend as Amount

type Choice is Data:
  Against{}
  For{}
  Abstain{}

type Vote is Data:
  Vote{name: T.Bytes, version: T.Bytes, id: T.Bytes, choice: Choice, nonce: Maybe<&2, T.Bytes>}

def Decision() -> Data:
  Maybe<&2, Vote>

def pad(+xs: T.Bytes) -> T.Bytes:
  List.append(&2, Nat, List.replicate(Nat, Nat.sub(32n, List.length(&2, Nat, xs)), 0n), xs)

def support(c: Choice) -> T.Bytes:
  match c:
    case Against{}: pad([0n])
    case For{}: pad([1n])
    case Abstain{}: pad([2n])

def uint() -> S.Format:
  S.Integer{False{}, 256n}

def extra(nonce: Maybe<&2, T.Bytes>) -> S.Fields:
  match nonce:
    case None{}: []
    case Some{_}: [S.Field{"voter", "address"}, S.Field{"nonce", "uint256"}]

def replay(signer: T.Bytes, nonce: Maybe<&2, T.Bytes>) -> T.Values:
  match nonce:
    case None{}: T.Stop{}
    case Some{n}: T.Scalar{S.Address{}, pad(signer), T.Scalar{uint(), n, T.Stop{}}}

def ballot(net: I.Network, governor: T.Bytes, signer: T.Bytes, vote: Vote) -> T.Document:
  Vote{name, version, id, choice, +nonce} = vote
  domain : S.Schema = [S.Decl{"EIP712Domain", [S.Field{"name", "string"}, S.Field{"version", "string"}, S.Field{"chainId", "uint256"}, S.Field{"verifyingContract", "address"}]}]
  message : S.Schema = [S.Decl{"Ballot", S.Field{"proposalId", "uint256"} <> S.Field{"support", "uint8"} <> extra(nonce)}]
  d : T.Values = T.Content{S.Utf8{}, name, T.Content{S.Utf8{}, version, T.Scalar{uint(), pad(I.chain(net)), T.Scalar{S.Address{}, pad(governor), T.Stop{}}}}}
  m : T.Values = T.Scalar{uint(), id, T.Scalar{S.Integer{False{}, 8n}, support(choice), replay(signer, nonce)}}
  T.Document{T.Record{domain, d}, T.Record{message, m}}

def fields(a: S.Fields, b: S.Fields) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case S.Field{n, t} <> xs S.Field{m, u} <> ys: String.eq(n, m) && (String.eq(t, u) && fields(xs, ys))
    case _ _: False{}

def schema(a: S.Schema, b: S.Schema) -> Bool:
  match a b:
    case Con{S.Decl{n, xs}, Nil{}} Con{S.Decl{m, ys}, Nil{}}: String.eq(n, m) && fields(xs, ys)
    case _ _: False{}

def values(a: T.Values, b: T.Values) -> Bool:
  match a b:
    case T.Stop{} T.Stop{}: True{}
    case T.Content{S.Utf8{}, x, xs} T.Content{S.Utf8{}, y, ys}: I.equal_bytes(x, y) && values(xs, ys)
    case T.Scalar{S.Address{}, x, xs} T.Scalar{S.Address{}, y, ys}: I.equal_bytes(x, y) && values(xs, ys)
    case T.Scalar{S.Integer{False{}, n}, x, xs} T.Scalar{S.Integer{False{}, m}, y, ys}:
      Nat.is_eq(n, m) && (I.equal_bytes(x, y) && values(xs, ys))
    case _ _: False{}

def record(a: T.Record, b: T.Record) -> Bool:
  T.Record{ds, xs} = a
  T.Record{ms, ys} = b
  schema(ds, ms) && values(xs, ys)

def matches(a: T.Document, b: T.Document) -> Bool:
  T.Document{d, m} = a
  T.Document{e, n} = b
  record(d, e) && record(m, n)

def printable(xs: T.Bytes) -> Bool:
  match xs:
    case Nil{}: True{}
    case +n <> tail: Nat.is_le(32n, n) && (Nat.is_lt(n, 127n) && printable(tail))

def ascii(xs: T.Bytes) -> String:
  match xs:
    case Nil{}: ""
    case n <> rest: SCon{Chr{U32.from_nat(n)}, ascii(rest)}

def label(+xs: T.Bytes) -> Bool:
  Nat.is_le(List.length(&2, Nat, xs), 64n) && printable(xs)

def digits(xs: T.Bytes) -> Bool:
  match xs:
    case Nil{}: True{}
    case n <> rest: Nat.is_lt(n, 256n) && digits(rest)

def sized(+xs: T.Bytes, width: Nat) -> Bool:
  digits(xs) && Nat.is_eq(List.length(&2, Nat, xs), width)

def counter(nonce: Maybe<&2, T.Bytes>) -> Bool:
  match nonce:
    case None{}: True{}
    case Some{n}: sized(n, 32n)

def decoded(xs: T.Bytes, result: Maybe<&2, T.Bytes>) -> Bool:
  match result:
    case None{}: False{}
    case Some{ys}: I.equal_bytes(xs, ys)

def valid(+governor: T.Bytes, signer: T.Bytes, vote: Vote) -> Bool:
  Vote{name, version, id, _, nonce} = vote
  pins = sized(governor, 20n) && (sized(signer, 20n) && decoded(governor, D.hex(D.hex_encode(governor))))
  pins && ((label(name) && label(version)) && (sized(id, 32n) && counter(nonce)))

def choice(+xs: T.Bytes) -> Choice:
  Bool.pick(Choice, I.equal_bytes(xs, support(Against{})), Against{}, Bool.pick(Choice, I.equal_bytes(xs, support(For{})), For{}, Abstain{}))

def nonce(rest: T.Values) -> Maybe<&2, T.Bytes>:
  match rest:
    case T.Scalar{_, _, T.Scalar{_, n, _}}: Some{n}
    case _: None{}

# Extract a candidate only. The full document must match its canonical encoding.
def candidate(doc: T.Document) -> Decision:
  match doc:
    case T.Document{T.Record{_, T.Content{_, name, T.Content{_, version, _}}}, T.Record{_, T.Scalar{_, id, T.Scalar{_, c, rest}}}}:
      Some{Vote{name, version, id, choice(c), nonce(rest)}}
    case _: None{}

def accept(ok: Bool, vote: Vote) -> Decision:
  match ok:
    case True{}: Some{vote}
    case False{}: None{}

def check(m: Decision, doc: T.Document, net: I.Network, +g: T.Bytes, +s: T.Bytes) -> Decision:
  match m:
    case None{}: None{}
    case Some{+v}: accept(matches(doc, ballot(net, g, s, v)) && valid(g, s, v), v)

def decide(+doc: T.Document, net: I.Network, g: T.Bytes, s: T.Bytes) -> Decision:
  check(candidate(doc), doc, net, g, s)

def scope(net: I.Network) -> String:
  "vote:" ++ I.profile(net)

def word(c: Choice) -> String:
  match c:
    case Against{}: "against (0)"
    case For{}: "for (1)"
    case Abstain{}: "abstain (2)"

def nonce_line(n: Maybe<&2, T.Bytes>) -> String:
  match n:
    case None{}: "No voter or nonce in this ballot. The contract counts one vote per account."
    case Some{x}: "Nonce: " ++ Amount.decimal(x)

def Lines() -> Data:
  List<&2, String>

def lines(+net: I.Network, g: T.Bytes, s: T.Bytes, vote: Vote) -> Lines:
  Vote{name, version, id, c, n} = vote
  ["Action: Governor vote (Ballot)",
   "Network: " ++ I.name(net) ++ " chain ID: " ++ Amount.decimal(I.chain(net)),
   "Governor: 0x" ++ D.hex_encode(g),
   "App: \"" ++ ascii(name) ++ "\"",
   "Version: \"" ++ ascii(version) ++ "\"",
   "Proposal ID: " ++ Amount.decimal(id),
   "Choice: " ++ word(c),
   "Voter: 0x" ++ D.hex_encode(s),
   nonce_line(n),
   "Sigmoid does not know what this proposal does.",
   "Anyone with this signature can submit your vote."]
