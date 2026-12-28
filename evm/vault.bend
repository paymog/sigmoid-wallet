import Base
import ./intent.bend as I
import ./encode.bend as Encode
import ./envelope.bend as E
import ./review-field.bend as F
import ./policy.bend as Policy
import ../amount.bend as Amount
import ../decoding.bend as D
import ../spend/facts.bend as Spend
import ../spend/rules.bend as R

type Terms is Data:
  Terms{nonce: I.Octets, tip: I.Octets, cap: I.Octets, gas: I.Octets, redeem: Bool, amount: I.Octets}

type Request is Data:
  Request{terms: Terms, fee: Word(256n)}

def Decision() -> Data:
  Maybe<&2, Request>

def call(redeem: Bool, +s: I.Octets, x: I.Octets) -> I.Octets:
  match redeem:
    case False{}: 68n <> 110n <> 85n <> 63n <> 101n <> E.join(x, E.address(s, [192n]))
    case True{}: 100n <> 186n <> 8n <> 118n <> 82n <> E.join(x, E.address(s, E.address(s, [192n])))

def fields(net: I.Network, s: I.Octets, v: I.Octets, p: Terms) -> I.Octets:
  Terms{n, t, c, g, redeem, x} = p
  tail = Encode.addr_then(v, 128n <> 184n <> call(redeem, s, x))
  Encode.int_then(I.chain(net), Encode.int_then(n, Encode.int_then(t, Encode.int_then(c, Encode.int_then(g, tail)))))

# Unsigned payloads fit in one length byte. A signature can push a redemption past 255.
def raw(net: I.Network, s: I.Octets, v: I.Octets, p: Terms) -> I.Octets:
  +xs = fields(net, s, v, p)
  2n <> 248n <> List.length(&2, Nat, xs) <> xs

def signed(net: I.Network, s: I.Octets, v: I.Octets, request: Request, sig: I.Octets) -> I.Octets:
  Request{p, _} = request
  +xs = E.join(fields(net, s, v, p), sig)
  +size = List.length(&2, Nat, xs)
  Bool.pick(Unit -> I.Octets, Nat.is_lt(size, 256n), _ => 2n <> 248n <> size <> xs, _ => E.packet(xs))(Unit{})

def action(xs: I.Octets) -> Bool:
  match xs:
    case _ <> _ <> size <> _: Nat.is_eq(size, 100n)
    case _: False{}

def candidate(bytes: I.Octets) -> Terms:
  id = E.scalar(List.drop(&2, Nat, bytes, 3n))
  +n = E.scalar(I.rest(id))
  +t = E.scalar(I.rest(n))
  +c = E.scalar(I.rest(t))
  +g = E.scalar(I.rest(c))
  +tail = I.rest(E.split(List.drop(&2, Nat, I.rest(g), 1n), 20n))
  x = List.take(&2, Nat, List.drop(&2, Nat, tail, 7n), 32n)
  Terms{I.bytes(n), I.bytes(t), I.bytes(c), I.bytes(g), action(tail), x}

def valid(+s: I.Octets, +v: I.Octets, +a: I.Octets, p: Terms) -> Bool:
  Terms{n, t, c, g, _, +x} = p
  pins = E.pair(s, v, a) && (Bool.not(I.equal_bytes(s, v)) && Bool.not(I.equal_bytes(s, a)))
  amount = F.sized(x, 32n) && Bool.not(I.equal_bytes(x, List.replicate(Nat, 32n, 0n)))
  E.fees(n, t, c, g) && (pins && amount)

def cost(p: Terms) -> Maybe<&2, Word(256n)>:
  Terms{_, _, c, g, _, _} = p
  Policy.cost(g, c)

def accept(ok: Bool, +p: Terms) -> Decision:
  match ok:
    case False{}: None{}
    case True{}: Maybe.map(&2, Word(256n), Request, fee => Request{p, fee}, cost(p))

def check(bytes: I.Octets, net: I.Network, +s: I.Octets, +v: I.Octets, a: I.Octets, +p: Terms) -> Decision:
  accept(valid(s, v, a, p) && I.equal_bytes(bytes, raw(net, s, v, p)), p)

def decide(+bytes: I.Octets, net: I.Network, s: I.Octets, v: I.Octets, a: I.Octets) -> Decision:
  check(bytes, net, s, v, a, candidate(bytes))

def facts(signer: String, net: I.Network, +v: I.Octets, a: I.Octets, request: Request) -> Spend.Facts:
  Request{Terms{_, _, _, _, redeem, x}, fee} = request
  +domain = I.spending(net)
  token = Bool.pick(I.Octets, redeem, v, a)
  Spend.Facts{domain, signer, R.Transfer{}, domain ++ ":erc20:" ++ D.hex_encode(token), [Spend.Payment{"0x" ++ D.hex_encode(v), Policy.units(x)}], fee}

def lines(net: I.Network, s: I.Octets, v: I.Octets, a: I.Octets, p: Terms) -> List<&2, String>:
  Terms{n, t, c, g, +redeem, x} = p
  +account = "your account 0x" ++ D.hex_encode(s)
  List.append(&2, String, ["Action: " ++ Bool.pick(String, redeem, "Redeem vault shares", "Deposit assets"),
    "Network: " ++ I.profile(net), "Vault: 0x" ++ D.hex_encode(v), "Asset named by you: 0x" ++ D.hex_encode(a),
    "Exact input (base units): " ++ Amount.decimal(x), Bool.pick(String, redeem, "Input: vault shares", "Input: assets"),
    "Receiver: " ++ account, "Owner: " ++ account], E.gas(n, t, c, g, [
    "There is no minimum. The vault decides how much you receive.",
    "A preview is not part of what you sign. The vault can change its rate, fees or code.",
    "The signer does not know this vault and cannot check the asset you named."]))

def review(signer: String, +net: I.Network, +s: I.Octets, +v: I.Octets, +a: I.Octets, +request: Request) -> Policy.Accepted<Request>:
  Request{+p, _} = request
  scope = I.scope(net) ++ ":vault:" ++ D.hex_encode(a)
  Policy.Accepted{request, scope, lines(net, s, v, a, p), raw(net, s, v, p), facts(signer, net, v, a, request)}
