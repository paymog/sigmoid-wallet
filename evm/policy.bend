import Base
import ./intent.bend as I
import ./deposit.bend as Deposit
import ./token.bend as T
import ./review.bend as Review
import ./address.bend as Address
import ../amount-word.bend as A
import ../decoding.bend as D
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import bend-kit-int@0.2.0.0/int.bend as Int

type Accepted<-P: Data> is Data:
  Accepted{plan: P, scope: String, lines: List<&2, String>, preimage: I.Octets, facts: F.Facts}

def units(xs: I.Octets) -> Word(256n):
  A.from_le(32n, List.reverse(&2, Nat, xs))

def cost(gas: I.Octets, cap: I.Octets) -> Maybe<&2, Word(256n)>:
  Int.Int.checked(256n, Int.Int.mul_ov(256n, False{}, units(gas), units(cap)))

def finish(-P: Data, fee: Maybe<&2, Word(256n)>, review: Maybe<&2, List<&2, String>>, plan: P, scope: String, preimage: I.Octets,
  signer: String, network: I.Network, asset: String, to: I.Octets, value: I.Octets, allowed: Bool) -> I.Parse(Accepted<P>):
  match fee review allowed:
    case None{} _ _: Fail{"EVM maximum fee exceeds 256 bits"}
    case Some{_} None{} _: Fail{"EVM recipient address did not round trip"}
    case Some{_} Some{_} False{}: Fail{Deposit.warning()}
    case Some{amount} Some{lines} True{}:
      +net = I.spending(network)
      payment : F.Payment = F.Payment{"0x" ++ D.hex_encode(to), units(value)}
      Done{Accepted{plan, scope, lines, preimage, F.Facts{net, signer, R.Transfer{}, net ++ asset, [payment], amount}}}

def deposit.check(f: I.Family, to: I.Octets) -> Bool:
  match f:
    case I.EthereumL1{}: False{}
    case I.Rollup{}: False{}
    case I.Hyper{}: String.eq("0x" ++ D.hex_encode(to), Deposit.address())

def deposit(p: I.Plan) -> Bool:
  I.Plan{_, _, net, I.Transfer{_, _, _, _, _, to, _}} = p
  deposit.check(I.family(net), to)

def native(signer: String, +p: I.Plan, scale: Nat) -> I.Parse(Accepted<I.Plan>):
  I.Plan{_, _, network, I.Transfer{_, _, _, cap, gas, to, +value}} = p
  finish(I.Plan, cost(gas, cap), Address.review(D.hex_encode, p), p, Review.scope(p), I.preimage(p), signer, network, ":native", to, value,
    Bool.not(deposit(p)) || Deposit.valid(value, scale))

def project(notice: Maybe<&2, String>, accepted: Accepted<I.Plan>) -> Accepted<I.Plan>:
  match notice:
    case None{}: accepted
    case Some{warning}:
      Accepted{p, scope, lines, preimage, F.Facts{net, signer, action, asset, _, fee}} = accepted
      Accepted{p, scope, warning <> lines, preimage, F.Facts{net, signer, action, asset, [], fee}}

def reviewed(+accepted: Accepted<I.Plan>) -> Accepted<I.Plan>:
  Accepted{p, _, _, _, F.Facts{_, signer, _, _, _, _}} = accepted
  project(Review.notice(signer, p), accepted)

def token(signer: String, +p: T.Payment) -> I.Parse(Accepted<T.Payment>):
  T.Payment{+net, _, _, cap, gas, contract, to, value} = p
  finish(T.Payment, cost(gas, cap), Some{T.lines(~D.hex_encode, p)}, p, T.scope(net), T.raw(p), signer, net, ":erc20:" ++ D.hex_encode(contract), to, value, True{})

# Keep the scale symbolic in the proof. The checker cannot expand 10^10.
def decide(raw: I.Octets, network: I.Network, signer: String, scale: Nat) -> I.Parse(Accepted<I.Plan>):
  Result.bind(&2, &2, String, I.Plan, Accepted<I.Plan>, I.prepare(raw, network), p => native(signer, p, scale))

def decide_token(raw: I.Octets, network: I.Network, signer: String) -> I.Parse(Accepted<T.Payment>):
  Result.bind(&2, &2, String, T.Payment, Accepted<T.Payment>, T.prepare(raw, network), p => token(signer, p))
