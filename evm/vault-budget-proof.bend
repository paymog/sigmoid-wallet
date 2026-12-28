import Base
import ./vault.bend as V
import ./envelope-proof.bend as L
import ./intent.bend as I
import ./policy.bend as Policy
import ./grant-proof.bend as G
import ../decoding.bend as D
import ../spend/decision.bend as Gate
import ../spend/rules.bend as R
import ../spend/sum-proof.bend as Sum

def asset(net: I.Network, v: I.Octets, a: I.Octets, p: V.Terms) -> String:
  V.Terms{_, _, _, _, redeem, _} = p
  I.spending(net) ++ ":erc20:" ++ D.hex_encode(Bool.pick(I.Octets, redeem, v, a))

def input(p: V.Terms) -> Word(256n):
  V.Terms{_, _, _, _, _, x} = p
  Policy.units(x)

# Charging a redemption to the underlying asset would bypass a lower share cap.
law vault_ceiling:
  for +net: I.Network
  for +v: I.Octets
  for +a: I.Octets
  for +p: V.Terms
  for +r: R.Rules
  for +signer: String
  for +fee: Word(256n)
  for +own: String
  for +ctx: Gate.Context
  for +cap: Word(256n)
  for +hit: {G.cap_for(R.find(r, asset(net, v, a, p))) == Some{cap} : Maybe<&2, Word(256n)>}
  for ok: {L.allowed(V.facts(signer, net, v, a, V.Request{p, fee}), r, own, ctx) == True{} : Bool}
  {Nat.is_le(Sum.value(input(p)), Sum.value(cap)) == True{} : Bool}

def vault_ceiling(net, v, a, p, r, signer, fee, own, ctx, cap, hit, ok):
  V.Terms{_, _, _, _, _, _} = p
  L.ceiling(I.spending(net), asset(net, v, a, p), "0x" ++ D.hex_encode(v), input(p), r, signer, fee, own, ctx, cap, hit, ok)
