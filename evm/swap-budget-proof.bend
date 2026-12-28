import Base
import ./swap.bend as S
import ./policy.bend as Policy
import ./uniswap.bend as U
import ./grant-proof.bend as G
import ../decoding.bend as D
import ../spend/decision.bend as Gate
import ../spend/decision-proof.bend as Decision
import ../spend/allow.bend as Allow
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ../spend/sum-proof.bend as Sum
import bend-mathlib@0.8.0.0/bool.bend as B

def asset(p: S.Terms) -> String:
  S.Terms{_, _, _, _, a, _, _, _, _, _} = p
  "evm:1:erc20:" ++ D.hex_encode(a)

def input(p: S.Terms) -> Word(256n):
  S.Terms{_, _, _, _, _, _, _, _, x, _} = p
  Policy.units(x)

def allowed(+facts: F.Facts, +r: R.Rules, +own: String, +ctx: Gate.Context) -> Bool:
  Decision.empty(Gate.check(Gate.Reasons, Some{Gate.Evidence{facts, own, []}}, r, errors => errors, _ => _ => _ => f => f(ctx)))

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
  for ok: {allowed(S.facts(signer, S.Swap{p, fee}), r, own, ctx) == True{} : Bool}
  {Nat.is_le(Sum.value(input(p)), Sum.value(cap)) == True{} : Bool}

def swap_ceiling(p, r, signer, fee, own, ctx, cap, hit, ok):
  S.Terms{_, _, _, _, _, _, _, _, _, _} = p
  +facts = S.facts(signer, S.Swap{p, fee})
  +e : Maybe<&2, Gate.Evidence> = Some{Gate.Evidence{facts, own, []}}
  +m = F.total([F.Payment{U.router(), input(p)}])
  %G.charge(False{}, U.router(), input(p), cap) : {_ == True{} : Bool}
  G.necessary(m, r, asset(p), fee, own, ctx, cap, hit, B.eq_true_of_and_right(Allow.allowed(r, facts), Decision.amounts(m, r, asset(p), fee, own, ctx),
    (%Decision.checks_exactly(e, r, ctx) : {_ == True{} : Bool}; ok)))
