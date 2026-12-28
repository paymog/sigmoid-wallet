import Base
import ./wire.bend as Wire

def Octets() -> Data:
  Wire.Octets

type Network is Data:
  Ethereum{}
  Sepolia{}
  HyperEVM{}
  HyperEVMMainnet{}
  BaseMainnet{}
  BaseSepolia{}

type Family is Data:
  EthereumL1{}
  Hyper{}
  Rollup{}

type Domain is Data:
  Domain{profile: String, id: Octets, scope: String, spending: String, name: String, family: Family}

def domain(net: Network) -> Domain:
  match net:
    case Ethereum{}: Domain{"eth:mainnet", [1n], "ETH:1", "evm:1", "Ethereum Mainnet", EthereumL1{}}
    case Sepolia{}: Domain{"eth:sepolia", [170n, 54n, 167n], "ETH:11155111", "evm:11155111", "Ethereum Sepolia", EthereumL1{}}
    case HyperEVM{}: Domain{"hype:testnet", [3n, 230n], "HYPE:998", "evm:998", "HyperEVM Testnet", Hyper{}}
    case HyperEVMMainnet{}: Domain{"hype:mainnet", [3n, 231n], "HYPE:999", "evm:999", "HyperEVM Mainnet", Hyper{}}
    case BaseMainnet{}: Domain{"base:mainnet", [33n, 5n], "BASE:8453", "base:8453", "Base Mainnet", Rollup{}}
    case BaseSepolia{}: Domain{"base:sepolia", [1n, 74n, 52n], "BASE:84532", "base:84532", "Base Sepolia", Rollup{}}

def profile.get(d: Domain) -> String:
  Domain{x, _, _, _, _, _} = d
  x

def profile(net: Network) -> String:
  profile.get(domain(net))

def supported() -> List<&2, Network>:
  [Ethereum{}, Sepolia{}, HyperEVM{}, HyperEVMMainnet{}, BaseMainnet{}, BaseSepolia{}]

def find(+key: String, nets: List<&2, Network>) -> Maybe<&2, Network>:
  match nets:
    case Nil{}: None{}
    case +net <> rest:
      Bool.pick(Unit -> Maybe<&2, Network>, String.eq(profile(net), key), _ => Some{net}, _ => find(key, rest))(Unit{})

def lookup(key: String) -> Maybe<&2, Network>:
  find(key, supported())

def chain.get(d: Domain) -> Octets:
  Domain{_, x, _, _, _, _} = d
  x

def chain(net: Network) -> Octets:
  chain.get(domain(net))

def scope.get(d: Domain) -> String:
  Domain{_, _, x, _, _, _} = d
  x

def scope(net: Network) -> String:
  scope.get(domain(net))

def spending.get(d: Domain) -> String:
  Domain{_, _, _, x, _, _} = d
  x

def spending(net: Network) -> String:
  spending.get(domain(net))

def name.get(d: Domain) -> String:
  Domain{_, _, _, _, x, _} = d
  x

def name(net: Network) -> String:
  name.get(domain(net))

def family.get(d: Domain) -> Family:
  Domain{_, _, _, _, _, x} = d
  x

def family(net: Network) -> Family:
  family.get(domain(net))

def symbol.get(f: Family) -> String:
  match f:
    case EthereumL1{}: "ETH"
    case Hyper{}: "HYPE"
    case Rollup{}: "ETH"

def symbol(net: Network) -> String:
  symbol.get(family(net))

def rollup.get(f: Family) -> Bool:
  match f:
    case EthereumL1{}: False{}
    case Hyper{}: False{}
    case Rollup{}: True{}

def rollup(net: Network) -> Bool:
  rollup.get(family(net))

def unsupported() -> String:
  "Base supports public profiles and offline signing only. The wallet cannot yet estimate data fees or track settlement."

def Parse(-A: Data) -> Data:
  Result<&2, &2, String, A>

def check(ok: Bool, error: String) -> Parse(Unit):
  match ok:
    case True{}:
      Done{Unit{}}
    case False{}:
      Fail{error}

type Field is Data:
  Field{bytes: Octets, rest: Octets}

def bytes(field: Field) -> Octets:
  Field{x, _} = field
  x

def rest(field: Field) -> Octets:
  Field{_, xs} = field
  xs

type Transfer is Data:
  Transfer{chain: Octets, nonce: Octets, tip: Octets, cap: Octets, gas: Octets, to: Octets, value: Octets}

def short_body(tag: Nat, +payload: Octets) -> Parse(Octets):
  do Result<&2, &2, String, Octets>:
    +size : Nat = List.length(&2, Nat, payload)
    _ : Unit <- check(Nat.is_lt(size, 56n) && Nat.is_eq(tag, 192n+size), "Invalid EIP-1559 list length")
    return payload

def long_body(tail: Octets) -> Parse(Octets):
  match tail:
    case Nil{}:
      Fail{"Invalid EIP-1559 list length"}
    case Con{+size, +payload}:
      do Result<&2, &2, String, Octets>:
        _ : Unit <- check(Bool.not(Nat.is_lt(size, 56n)) && Nat.is_eq(List.length(&2, Nat, payload), size), "Invalid EIP-1559 list length")
        return payload

def tagged_body(type_two: Bool, long: Bool, tag: Nat, tail: Octets) -> Parse(Octets):
  match type_two long:
    case False{} _:
      Fail{"Expected an unsigned EIP-1559 type 2 transaction"}
    case True{} True{}:
      long_body(tail)
    case True{} False{}:
      short_body(tag, tail)

def body(raw: Octets) -> Parse(Octets):
  match raw:
    case Con{kind, Con{+tag, tail}}:
      tagged_body(Nat.is_eq(kind, 2n), Nat.is_eq(tag, 248n), tag, tail)
    case _:
      Fail{"Expected an unsigned EIP-1559 type 2 transaction"}

def head_ge(xs: Octets, n: Nat) -> Bool:
  match xs:
    case Con{b, _}:
      Nat.is_ge(b, n)
    case Nil{}:
      False{}

def integer_payload(ok: Bool, size: Nat, +tail: Octets) -> Parse(Field):
  match ok:
    case False{}:
      Fail{"EIP-1559 integer exceeds field width"}
    case True{}:
      do Result<&2, &2, String, Field>:
        +n : Nat = size
        +x : Octets = List.take(&2, Nat, tail, n)
        min : Nat = Bool.pick(Nat, Nat.is_eq(n, 1n), 128n, 1n)
        _ : Unit <- check(Nat.is_eq(List.length(&2, Nat, x), n) && head_ge(x, min), "Noncanonical or truncated EIP-1559 integer")
        return Field{x, List.drop(&2, Nat, tail, n)}

def small_integer(zero: Bool, b: Nat, tail: Octets) -> Parse(Field):
  match zero:
    case True{}:
      Fail{"Noncanonical EIP-1559 zero"}
    case False{}:
      Done{Field{[b], tail}}

def tagged_integer(empty: Bool, small: Bool, +tag: Nat, +width: Nat, tail: Octets) -> Parse(Field):
  match empty small:
    case True{} _:
      Done{Field{[], tail}}
    case False{} False{}:
      +n = Nat.sub(tag, 128n)
      integer_payload(Nat.is_le(n, width), n, tail)
    case False{} True{}:
      small_integer(Nat.is_eq(tag, 0n), tag, tail)

def integer(xs: Octets, width: Nat) -> Parse(Field):
  match xs:
    case Con{+tag, tail}:
      tagged_integer(Nat.is_eq(tag, 128n), Nat.is_lt(tag, 128n), tag, width, tail)
    case Nil{}:
      Fail{"Missing EIP-1559 integer"}

def address_payload(+tail: Octets) -> Parse(Field):
  do Result<&2, &2, String, Field>:
    +to : Octets = List.take(&2, Nat, tail, 20n)
    _ : Unit <- check(Nat.is_eq(List.length(&2, Nat, to), 20n), "Truncated destination address")
    return Field{to, List.drop(&2, Nat, tail, 20n)}

def tagged_address(ok: Bool, tail: Octets) -> Parse(Field):
  match ok:
    case True{}:
      address_payload(tail)
    case False{}:
      Fail{"Expected a 20-byte destination address"}

def address(xs: Octets) -> Parse(Field):
  match xs:
    case Con{tag, tail}:
      tagged_address(Nat.is_eq(tag, 148n), tail)
    case Nil{}:
      Fail{"Expected a 20-byte destination address"}

def equal_bytes(a: Octets, b: Octets) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Nat.is_eq(x, y) && equal_bytes(xs, ys)
    case _ _:
      False{}

def native_only(xs: Octets) -> Parse(Unit):
  check(equal_bytes(xs, [128n, 192n]), "Expected empty calldata and access list for a native transfer")

def ordered_lex(a: Octets, b: Octets) -> Bool:
  match a b:
    case Con{+x, xs} Con{+y, ys}:
      Nat.is_lt(x, y) || (Nat.is_eq(x, y) && ordered_lex(xs, ys))
    case _ _:
      True{}

def ordered(+a: Octets, +b: Octets) -> Bool:
  +an = List.length(&2, Nat, a)
  +bn = List.length(&2, Nat, b)
  Nat.is_lt(an, bn) || (Nat.is_eq(an, bn) && ordered_lex(a, b))

def after_value(id: Octets, nonce: Octets, tip: Octets, cap: Octets, gas: Octets, to: Octets, +field: Field) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    _ : Unit <- native_only(rest(field))
    return Transfer{id, nonce, tip, cap, gas, to, bytes(field)}

def after_address(id: Octets, nonce: Octets, tip: Octets, cap: Octets, gas: Octets, +field: Field) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    v : Field <- integer(rest(field), 32n)
    after_value(id, nonce, tip, cap, gas, bytes(field), v)

def after_gas(id: Octets, nonce: Octets, tip: Octets, cap: Octets, +field: Field) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    +gas : Octets = bytes(field)
    _ : Unit <- check(ordered([82n, 8n], gas), "Gas limit is below intrinsic cost")
    to : Field <- address(rest(field))
    after_address(id, nonce, tip, cap, gas, to)

def after_cap(id: Octets, nonce: Octets, +tip: Octets, +field: Field) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    +cap : Octets = bytes(field)
    _ : Unit <- check(ordered(tip, cap), "Priority fee exceeds max fee")
    gas : Field <- integer(rest(field), 8n)
    after_gas(id, nonce, tip, cap, gas)

def after_tip(id: Octets, nonce: Octets, +field: Field) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    cap : Field <- integer(rest(field), 32n)
    after_cap(id, nonce, bytes(field), cap)

def after_nonce(id: Octets, +field: Field) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    +nonce : Octets = bytes(field)
    _ : Unit <- check(ordered(nonce, [255n, 255n, 255n, 255n, 255n, 255n, 255n, 254n]), "Nonce exceeds EIP-2681 limit")
    tip : Field <- integer(rest(field), 32n)
    after_tip(id, nonce, tip)

def after_chain(network: Network, +field: Field) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    +id : Octets = bytes(field)
    _ : Unit <- check(equal_bytes(id, chain(network)), "Transaction chain ID does not match the network")
    nonce : Field <- integer(rest(field), 8n)
    after_nonce(id, nonce)

def decode(payload: Octets, network: Network) -> Parse(Transfer):
  do Result<&2, &2, String, Transfer>:
    field : Field <- integer(payload, 32n)
    after_chain(network, field)

type Plan is Data:
  Plan{raw: Octets, payload: Octets, network: Network, transfer: Transfer}

def prepare_body(raw: Octets, +payload: Octets, +network: Network) -> Parse(Plan):
  do Result<&2, &2, String, Plan>:
    t : Transfer <- decode(payload, network)
    return Plan{raw, payload, network, t}

def prepare(+raw: Octets, network: Network) -> Parse(Plan):
  do Result<&2, &2, String, Plan>:
    payload : Octets <- body(raw)
    prepare_body(raw, payload, network)

def preimage(plan: Plan) -> Octets:
  Plan{raw, _, _, _} = plan
  raw

def signed(plan: Plan, signature: Octets) -> Octets:
  Plan{_, payload, _, _} = plan
  Wire.signed_packet(payload, signature)
