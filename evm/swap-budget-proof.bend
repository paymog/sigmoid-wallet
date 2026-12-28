import Base
import ./envelope-proof.bend as P
import ./swap.bend as S
import ./policy.bend as Policy
import ./uniswap.bend as U
import ./grant-proof.bend as G
import ../decoding.bend as D
import ../spend/decision.bend as Gate
import ../spend/rules.bend as R
import ../spend/sum-proof.bend as Sum

def asset(p: S.Terms) -> String:
  S.Terms{_, _, _, _, a, _, _, _, _, _} = p
  "evm:1:erc20:" ++ D.hex_encode(a)

def input(p: S.Terms) -> Word(256n):
  S.Terms{_, _, _, _, _, _, _, _, x, _} = p
  Policy.units(x)

# A small output floor does not reduce the charge for the input.
law swap_ceiling:
  for +p: S.Terms
  for +r: R.Rules
  for +signer: String
  for +fee: Word(256n)
  for +own: String
  for +ctx: Gate.Context
  for +cap: Word(256n)
  for +hit: {G.cap_for(R.find(r, asset(p))) == Some{cap} : Maybe<&2, Word(256n)>}
  for ok: {P.allowed(S.facts(signer, S.Swap{p, fee}), r, own, ctx) == True{} : Bool}
  {Nat.is_le(Sum.value(input(p)), Sum.value(cap)) == True{} : Bool}

def swap_ceiling(p, r, signer, fee, own, ctx, cap, hit, ok):
  S.Terms{_, _, _, _, _, _, _, _, _, _} = p
  P.ceiling("evm:1", asset(p), U.router(), input(p), r, signer, fee, own, ctx, cap, hit, ok)
