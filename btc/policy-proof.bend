import Base
import ./spend.bend as S
import ./policy.bend as P
import ./balance-proof.bend as B
import ./payments-proof.bend as M
import ./intent.bend as I
import ./PROOF.bend as Proof
import ../bitcoin/tx.bend as Tx
import ../bitcoin/address.bend as Addr
import ../spend/facts.bend as F
import ../spend/decision.bend as G
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

def Ins() -> Data: List<&2, Tx.TxIn>
def Flags() -> Data: List<&2, Bool>

def funded(ins: Ins, prevs: B.Outs, flags: Flags) -> Type:
  match ins prevs flags:
    case Nil{} Nil{} Nil{}: Unit
    case Con{_, xs} Con{_, ys} Con{True{}, zs}: funded(xs, ys, zs)
    case _ _ _: Empty

def funding(+ins: Ins, +prevs: B.Outs, +flags: Flags, h: {S.verified(ins, prevs, flags) == True{} : Bool}) -> funded(ins, prevs, flags):
  match ins prevs flags:
    case Nil{} Nil{} Nil{}: Unit{}
    case Nil{} Nil{} Con{_, _}: Proof.impossible(h)
    case Nil{} Con{_, _} _: Proof.impossible(h)
    case Con{_, _} Nil{} _: Proof.impossible(h)
    case Con{_, _} Con{_, _} Nil{}: Proof.impossible(h)
    case Con{_, _} Con{_, _} Con{False{}, _}: Proof.impossible(h)
    case Con{_, +xs} Con{_, +ys} Con{True{}, +zs}: funding(xs, ys, zs, h)

def cost(+a: Maybe<&2, Int.U64>, +b: Maybe<&2, Int.U64>, +p: Nat, +s: Nat, input: B.exact(a, p), output: B.exact(b, s)) ->
    B.balanced(S.cost(a, b), p, s):
  match a b:
    case None{} _: Unit{}
    case Some{_} None{}: Unit{}
    case Some{+x} Some{+y}:
      %input : B.balanced(I.fee(x, y), _, s)
      %output : B.balanced(I.fee(x, y), B.value(x), _)
      B.fee(x, y, Int.U64.is_le(y, x), {==})

def spec(+ins: Ins, +os: B.Outs, +prevs: B.Outs, flags: Flags, +net: Addr.Network, wsh: Bool, sums: S.Checksums, +keys: S.Keys, signer: String, own: String, e: G.Evidence) -> Type:
  &ps: S.Payments -> &fee: Int.U64 ->
    {e == G.Evidence{F.Facts{S.network(net), signer, R.Transfer{}, S.network(net), ps, P.units(fee)}, own, P.sort(P.outpoints(ins))} : G.Evidence} &
    funded(ins, prevs, flags) & M.covers(net, wsh, os, sums, keys, ps) &
    {Nat.add(Nat.add(M.paid(ps), M.change(os, keys)), Word.to_nat(256n, P.units(fee))) == B.total(prevs) : Nat}

def on_some(post: G.Evidence -> Type, result: Maybe<&2, G.Evidence>) -> Type:
  match result:
    case None{}: Unit
    case Some{e}: post(e)

def assemble(+yes: Bool, +fee: Maybe<&2, Int.U64>, +xs: Maybe<&2, S.Payments>, +ins: Ins, +os: B.Outs, +prevs: B.Outs, +flags: Flags,
    +net: Addr.Network, +wsh: Bool, +sums: S.Checksums, +keys: S.Keys, +signer: String, +own: String,
    verified: {S.verified(ins, prevs, flags) == yes : Bool}, exact: B.balanced(fee, B.total(prevs), B.total(os)), rows: M.ok(net, wsh, os, sums, keys, xs)) ->
    on_some(e => spec(ins, os, prevs, flags, net, wsh, sums, keys, signer, own, e), S.assemble(yes, fee, xs, ins, S.network(net), signer, own)):
  match yes fee xs:
    case False{} _ _: Unit{}
    case True{} None{} _: Unit{}
    case True{} Some{_} None{}: Unit{}
    case True{} Some{+v} Some{+ps}:
      (coverage, sum) = rows
      +sent = Nat.add(M.paid(ps), M.change(os, keys))
      +word = Word.to_nat(256n, P.units(v))
      balance : {Nat.add(sent, word) == B.total(prevs) : Nat} = (
        %Equal.sym(Nat, sent, B.total(os), sum) : {Nat.add(_, word) == B.total(prevs) : Nat}
        %Equal.sym(Nat, word, B.value(v), M.widen(v)) : {Nat.add(B.total(os), _) == B.total(prevs) : Nat}
        exact
      )
      (ps, (v, ({==}, (funding(ins, prevs, flags, verified), (coverage, balance)))))

def decided(post: G.Evidence -> Type, r: I.Reviewed, decision: S.Decision) -> Type:
  S.Decision{returned, result} = decision
  {returned == r : I.Reviewed} & on_some(post, result)

def accepted(-post: G.Evidence -> Type, +r: I.Reviewed, +result: Maybe<&2, G.Evidence>, +returned: I.Reviewed, +e: G.Evidence,
    success: {S.Decision{r, result} == S.Decision{returned, Some{e}} : S.Decision}, proof: on_some(post, result)) ->
    {returned == r : I.Reviewed} & post(e):
  %success : decided(post, r, _)
  ({==}, proof)

law reviewed_spend:
  for +v: Nat
  for +ins: Ins
  for +os: B.Outs
  for +lock: Nat
  for +prevs: B.Outs
  for +flags: Flags
  for +net: Addr.Network
  for +wsh: Bool
  for +sums: S.Checksums
  for +keys: S.Keys
  for +signer: String
  for +own: String
  for +returned: I.Reviewed
  for +e: G.Evidence
  for success: {S.decide(I.Reviewed{I.Plan{Tx.Tx{v, ins, os, lock}, prevs}, flags}, net, wsh, sums, keys, signer, own) == S.Decision{returned, Some{e}} : S.Decision}
  {returned == I.Reviewed{I.Plan{Tx.Tx{v, ins, os, lock}, prevs}, flags} : I.Reviewed} &
    spec(ins, os, prevs, flags, net, wsh, sums, keys, signer, own, e)

def reviewed_spend(v, ins, os, lock, prevs, flags, net, wsh, sums, keys, signer, own, returned, e, success):
  accepted(x => spec(ins, os, prevs, flags, net, wsh, sums, keys, signer, own, x),
    I.Reviewed{I.Plan{Tx.Tx{v, ins, os, lock}, prevs}, flags}, S.evidence(ins, os, prevs, flags, net, wsh, sums, keys, signer, own), returned, e, success,
    assemble(S.verified(ins, prevs, flags), S.cost(I.total(prevs), I.total(os)), S.payments(net, wsh, os, sums, keys), ins, os, prevs, flags, net, wsh, sums, keys, signer, own,
      {==}, cost(I.total(prevs), I.total(os), B.total(prevs), B.total(os), B.summed(prevs), B.summed(os)), M.ordered(net, wsh, os, sums, keys)))
