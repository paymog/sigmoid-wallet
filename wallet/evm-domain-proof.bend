import Base
import ./evm-domain.bend as D
import ../evm/intent.bend as Intent
import bend-mathlib@0.8.0.0/string.bend as S
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N

law network_exact:
  for +network: Intent.Network
  for +genesis: String
  for +chain: String
  for +root: String
  for +h: {D.matches(network, genesis, chain, root) == True{} : Bool}
  {D.quantity(Intent.chain(network)) == chain : String} & {genesis == root : String}

def network_exact(network, genesis, chain, root, h):
  +id = D.quantity(Intent.chain(network))
  +a = String.eq(id, chain)
  +b = String.eq(genesis, root)
  (S.eq_of_eq_true(id, chain, B.eq_true_of_and_left(a, b, h)), S.eq_of_eq_true(genesis, root, B.eq_true_of_and_right(a, b, h)))

law accepts_network:
  for +network: Intent.Network
  for +genesis: String
  {D.matches(network, genesis, D.quantity(Intent.chain(network)), genesis) == True{} : Bool}

def accepts_network(network, genesis):
  %S.eq_refl_sym(D.quantity(Intent.chain(network))) : {Bool.and(_, String.eq(genesis, genesis)) == True{} : Bool}
  S.eq_refl(genesis)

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
