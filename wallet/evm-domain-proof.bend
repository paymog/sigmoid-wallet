import Base
import ./evm-domain.bend as D
import ../evm/intent.bend as Intent
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

def exact(+net: Intent.Network, +pin: String, chain: String, named: String, canonical: String) -> Type:
  {D.quantity(Intent.chain(net)) == chain : String} & {D.anchor(net, pin) == pin : String} &
  {pin == named : String} & {pin == canonical : String}

def accepted(+net: Intent.Network, +pin: String, +chain: String, +named: String, +canonical: String,
    +h: {D.matches(net, pin, chain, named, canonical) == True{} : Bool}) -> exact(net, pin, chain, named, canonical):
  +id = D.quantity(Intent.chain(net))
  +root = D.anchor(net, pin)
  +a = String.eq(id, chain)
  +b = String.eq(root, pin)
  +c = String.eq(pin, named)
  +d = String.eq(pin, canonical)
  +rest = B.eq_true_of_and_right(a, b && (c && d), h)
  +last = B.eq_true_of_and_right(b, c && d, rest)
  (S.eq_of_eq_true(id, chain, B.eq_true_of_and_left(a, b && (c && d), h)),
   S.eq_of_eq_true(root, pin, B.eq_true_of_and_left(b, c && d, rest)),
   S.eq_of_eq_true(pin, named, B.eq_true_of_and_left(c, d, last)), S.eq_of_eq_true(pin, canonical, B.eq_true_of_and_right(c, d, last)))

def complete(+net: Intent.Network, +pin: String, +chain: String, +named: String, +canonical: String,
    h: exact(net, pin, chain, named, canonical)) -> {D.matches(net, pin, chain, named, canonical) == True{} : Bool}:
  (a, b, c, d) = h
  +id = D.quantity(Intent.chain(net))
  %a : {D.matches(net, pin, _, named, canonical) == True{} : Bool}
  %c : {D.matches(net, pin, id, _, canonical) == True{} : Bool}
  %d : {D.matches(net, pin, id, pin, _) == True{} : Bool}
  %S.eq_refl_sym(id) : {Bool.and(_, String.eq(D.anchor(net, pin), pin) && (String.eq(pin, pin) && String.eq(pin, pin))) == True{} : Bool}
  %Equal.sym(String, D.anchor(net, pin), pin, b) : {String.eq(_, pin) && (String.eq(pin, pin) && String.eq(pin, pin)) == True{} : Bool}
  %S.eq_refl_sym(pin) : {Bool.and(_, String.eq(pin, pin) && String.eq(pin, pin)) == True{} : Bool}
  %S.eq_refl_sym(pin) : {Bool.and(_, String.eq(pin, pin)) == True{} : Bool}
  S.eq_refl(pin)

def identified(key: String, found: Maybe<&2, Intent.Network>) -> Type:
  match found:
    case None{}: Unit
    case Some{net}: {Intent.profile(net) == key : String}

def step(+key: String, +net: Intent.Network, +rest: List<&2, Intent.Network>, +ok: Bool,
    h: {String.eq(Intent.profile(net), key) == ok : Bool}, next: identified(key, Intent.find(key, rest))) ->
    identified(key, Bool.pick(Unit -> Maybe<&2, Intent.Network>, ok, _ => Some{net}, _ => Intent.find(key, rest))(Unit{})):
  match ok:
    case True{}: S.eq_of_eq_true(Intent.profile(net), key, h)
    case False{}: next

def sound(+key: String, +nets: List<&2, Intent.Network>) -> identified(key, Intent.find(key, nets)):
  match nets:
    case Nil{}: Unit{}
    case +net <> +rest:
      step(key, net, rest, String.eq(Intent.profile(net), key), {==}, sound(key, rest))

def selected(+net: Intent.Network) -> {Intent.lookup(Intent.profile(net)) == Some{net} : Maybe<&2, Intent.Network>}:
  match net:
    case Intent.Ethereum{}: {==}
    case Intent.Sepolia{}: {==}
    case Intent.HyperEVM{}: {==}
    case Intent.HyperEVMMainnet{}: {==}
    case Intent.BaseMainnet{}: {==}
    case Intent.BaseSepolia{}: {==}

# A node can echo a caller-supplied wrong pin twice. Base must also match block zero in the registry.
law admission:
  for +key: String
  for +network: Intent.Network
  for +pin: String
  for +chain: String
  for +named: String
  for +canonical: String
  identified(key, Intent.lookup(key)) &
  {Intent.lookup(Intent.profile(network)) == Some{network} : Maybe<&2, Intent.Network>} &
  ({D.matches(network, pin, chain, named, canonical) == True{} : Bool} -> exact(network, pin, chain, named, canonical)) &
  (exact(network, pin, chain, named, canonical) -> {D.matches(network, pin, chain, named, canonical) == True{} : Bool})

def admission(key, network, pin, chain, named, canonical):
  (sound(key, Intent.supported()), selected(network), h => accepted(network, pin, chain, named, canonical, h), complete(network, pin, chain, named, canonical))

# Superchain registry block-zero vectors, including a node that echoes the wrong pin.
def mainnet() -> String:
  "0xf712aa9241cc24369b143cf6dce85f0902a9731e70d66818a3a5845b296c73dd"

def sepolia() -> String:
  "0x0dcc9e089e30b90ddfc55be9a37dd15bc551aeee999d2e2b51414c54eaf934e4"

def base_vectors() ->
  {D.matches(Intent.BaseMainnet{}, mainnet(), "0x2105", mainnet(), mainnet()) == True{} : Bool} &
  {D.matches(Intent.BaseSepolia{}, sepolia(), "0x14a34", sepolia(), sepolia()) == True{} : Bool} &
  {D.matches(Intent.BaseMainnet{}, sepolia(), "0x2105", sepolia(), sepolia()) == False{} : Bool} &
  {D.matches(Intent.BaseSepolia{}, mainnet(), "0x14a34", mainnet(), mainnet()) == False{} : Bool} &
  {D.matches(Intent.BaseMainnet{}, mainnet(), "0x14a34", mainnet(), mainnet()) == False{} : Bool} &
  {D.matches(Intent.BaseSepolia{}, sepolia(), "0x2105", sepolia(), sepolia()) == False{} : Bool}:
  ({==}, {==}, {==}, {==}, {==}, {==})

law state_reads:
  for +tip: String
  {D.state_tag(Intent.Ethereum{}, Some{tip}) == D.Pinned{tip} : D.Tag} &
  {D.state_tag(Intent.Sepolia{}, Some{tip}) == D.Pinned{tip} : D.Tag} &
  {D.state_tag(Intent.BaseMainnet{}, Some{tip}) == D.Pinned{tip} : D.Tag} &
  {D.state_tag(Intent.BaseSepolia{}, Some{tip}) == D.Pinned{tip} : D.Tag} &
  {D.state_tag(Intent.HyperEVM{}, Some{tip}) == D.Latest{} : D.Tag} &
  {D.state_tag(Intent.HyperEVMMainnet{}, Some{tip}) == D.Latest{} : D.Tag}

def state_reads(tip):
  ({==}, {==}, {==}, {==}, {==}, {==})

law nonce_reads:
  {D.state_tag(Intent.Ethereum{}, None{}) == D.Pending{} : D.Tag} &
  {D.state_tag(Intent.Sepolia{}, None{}) == D.Pending{} : D.Tag} &
  {D.state_tag(Intent.BaseMainnet{}, None{}) == D.Pending{} : D.Tag} &
  {D.state_tag(Intent.BaseSepolia{}, None{}) == D.Pending{} : D.Tag} &
  {D.state_tag(Intent.HyperEVM{}, None{}) == D.Latest{} : D.Tag} &
  {D.state_tag(Intent.HyperEVMMainnet{}, None{}) == D.Latest{} : D.Tag}

def nonce_reads():
  ({==}, {==}, {==}, {==}, {==}, {==})

law reaches_genesis:
  for +height: Nat
  for +hash: String
  for +genesis: String
  for +h: {D.complete(height, hash, genesis) == True{} : Bool}
  {height == 0n : Nat} & {hash == genesis : String}

def reaches_genesis(height, hash, genesis, h):
  +a = Nat.is_eq(height, 0n)
  +b = String.eq(hash, genesis)
  (N.eq_of_is_eq(height, 0n, B.eq_true_of_and_left(a, b, h)), S.eq_of_eq_true(hash, genesis, B.eq_true_of_and_right(a, b, h)))
