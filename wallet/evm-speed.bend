import Base
import ./evm-budget.bend as B
import ../evm/intent.bend as I
import ../evm/token.bend as T
import ../evm/swap.bend as X
import ../evm/vault.bend as V
import ./vault-plan.bend as Plan

type Payment is Data:
  Native{sender: String, transfer: I.Transfer}
  Token{sender: String, payment: T.Payment, approval: Bool}
  Swap{sender: String, account: I.Octets, terms: X.Terms}
  Vault{sender: String, pins: Plan.Pins, terms: V.Terms}

def reprice(p: Payment, tip: I.Octets, price: I.Octets) -> Payment:
  match p:
    case Vault{s, pins, V.Terms{n, _, _, g, r, x}}:
      Vault{s, pins, V.Terms{n, tip, price, g, r, x}}
    case Swap{s, owner, X.Terms{n, _, _, g, a, b, f, d, x, y}}:
      Swap{s, owner, X.Terms{n, tip, price, g, a, b, f, d, x, y}}
    case Native{s, I.Transfer{chain, nonce, _, _, gas, to, value}}:
      Native{s, I.Transfer{chain, nonce, tip, price, gas, to, value}}
    case Token{s, T.Payment{net, nonce, _, _, gas, contract, to, units}, approval}:
      Token{s, T.Payment{net, nonce, tip, price, gas, contract, to, units}, approval}

def cancel(net: I.Network, sender: I.Octets, nonce: I.Octets, tip: I.Octets, price: I.Octets, gas: I.Octets) -> I.Transfer:
  I.Transfer{I.chain(net), nonce, tip, price, gas, sender, []}

type Fees is Data:
  Fees{tip: I.Octets, price: I.Octets}

def fees(p: Payment) -> Fees:
  match p:
    case Vault{_, _, V.Terms{_, tip, price, _, _, _}}: Fees{tip, price}
    case Swap{_, _, X.Terms{_, tip, price, _, _, _, _, _, _, _}}: Fees{tip, price}
    case Native{_, I.Transfer{_, _, tip, price, _, _, _}}: Fees{tip, price}
    case Token{_, T.Payment{_, _, tip, price, _, _, _, _}, _}: Fees{tip, price}

# The carry is the signed debt plus nine, so a funded column never underflows.
def fits(n: Nat, +old: I.Octets, +new: I.Octets, carry: Nat) -> Bool:
  match n:
    case 0n: Nat.is_le(carry, 9n)
    case 1n+k:
      due = Nat.add(carry, Nat.mul(11n, B.digit(old)))
      pad = Nat.sub(2550n, Nat.mul(10n, B.digit(new)))
      fits(k, B.rest(old), B.rest(new), Nat.div(Nat.add(pad, due), 256n))

def raised(old: I.Octets, new: I.Octets) -> Bool:
  fits(32n, List.reverse(&2, Nat, old), List.reverse(&2, Nat, new), 9n)

def increases(prior: List<&2, Fees>, +tip: I.Octets, +price: I.Octets) -> Bool:
  match prior:
    case Nil{}: True{}
    case Con{Fees{a, b}, rest}: raised(a, tip) && raised(b, price) && increases(rest, tip, price)

type Decision is Data:
  TooLow{}
  OverBudget{}
  Accept{}

def decide(ok: Bool, within: Bool) -> Decision:
  match ok within:
    case False{} _: TooLow{}
    case True{} False{}: OverBudget{}
    case True{} True{}: Accept{}

def check(prior: List<&2, Fees>, gas: Nat, +tip: I.Octets, +price: I.Octets, budget: I.Octets) -> Decision:
  decide(B.covers(0n, [], [1n], tip) && B.covers(0n, [], tip, price) && increases(prior, tip, price), B.covers(gas, price, [], budget))
