import Base
import ./evm-domain.bend as D
import ../evm/intent.bend as Intent
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

law network_exact:
  for +network: Intent.Network
  for +pin: String
  for +chain: String
  for +named: String
  for +canonical: String
  for +h: {D.matches(network, pin, chain, named, canonical) == True{} : Bool}
  {D.quantity(Intent.chain(network)) == chain : String} & ({pin == named : String} & {pin == canonical : String})

def network_exact(network, pin, chain, named, canonical, h):
  +id = D.quantity(Intent.chain(network))
  +a = String.eq(id, chain)
  +b = String.eq(pin, named)
  +c = String.eq(pin, canonical)
  +both = B.eq_true_of_and_right(a, b && c, h)
  (S.eq_of_eq_true(id, chain, B.eq_true_of_and_left(a, b && c, h)), (S.eq_of_eq_true(pin, named, B.eq_true_of_and_left(b, c, both)), S.eq_of_eq_true(pin, canonical, B.eq_true_of_and_right(b, c, both))))

law accepts_network:
  for +network: Intent.Network
  for +pin: String
  {D.matches(network, pin, D.quantity(Intent.chain(network)), pin, pin) == True{} : Bool}

def accepts_network(network, pin):
  %S.eq_refl_sym(D.quantity(Intent.chain(network))) : {Bool.and(_, String.eq(pin, pin) && String.eq(pin, pin)) == True{} : Bool}
  %S.eq_refl_sym(pin) : {Bool.and(_, String.eq(pin, pin)) == True{} : Bool}
  S.eq_refl(pin)

law state_reads:
  for +tip: String
  {D.state_tag(Intent.Ethereum{}, Some{tip}) == D.Pinned{tip} : D.Tag} &
  {D.state_tag(Intent.Sepolia{}, Some{tip}) == D.Pinned{tip} : D.Tag} &
  {D.state_tag(Intent.HyperEVM{}, Some{tip}) == D.Latest{} : D.Tag} &
  {D.state_tag(Intent.HyperEVMMainnet{}, Some{tip}) == D.Latest{} : D.Tag}

def state_reads(tip):
  ({==}, {==}, {==}, {==})

law nonce_reads:
  {D.state_tag(Intent.Ethereum{}, None{}) == D.Pending{} : D.Tag} &
  {D.state_tag(Intent.Sepolia{}, None{}) == D.Pending{} : D.Tag} &
  {D.state_tag(Intent.HyperEVM{}, None{}) == D.Latest{} : D.Tag} &
  {D.state_tag(Intent.HyperEVMMainnet{}, None{}) == D.Latest{} : D.Tag}

def nonce_reads():
  ({==}, {==}, {==}, {==})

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
