import Base
import ./build.bend as B
import ./message.bend as M
import ./policy.bend as P
import ./shape.bend as H
import ./token.bend as T
import ./intent.bend as I
import ../spend/facts.bend as F

type Payment is Data:
  Sol{recipient: B.Bytes, units: B.Bytes}
  Spl{source: B.Bytes, destination: B.Bytes, mint: B.Bytes, owner: B.Bytes, units: B.Bytes, decimals: Nat, creation: H.Creation}

type Approved is Data:
  Approved{payer: B.Bytes, account: B.Bytes, value: B.Bytes, payment: Payment, budget: H.Budget, fee: Word(256n), preimage: B.Bytes}

def Decision() -> Data: Result<&2, &2, String, Approved>

def scope(durable: Bool, main: Bool, token: Bool) -> String:
  Bool.pick(String, durable, "nonce:", "") ++ (B.scope(main) ++ Bool.pick(String, token, ":spl", ""))

def sysvar() -> B.Bytes:
  [6n,167n,213n,23n,25n,44n,86n,142n,224n,138n,132n,95n,115n,210n,151n,136n,207n,3n,92n,49n,69n,178n,26n,179n,68n,216n,6n,46n,169n,64n,0n,0n]

def system() -> B.Bytes: List.replicate(Nat, 32n, 0n)

def create(c: H.Creation, tail: B.Bytes) -> B.Bytes:
  match c:
    case H.Existing{}: tail
    case H.Create{}: 9n <> 6n <> 0n <> 3n <> 5n <> 4n <> 7n <> 6n <> 0n <> tail
    case H.Idempotent{}: 9n <> 6n <> 0n <> 3n <> 5n <> 4n <> 7n <> 6n <> 1n <> 1n <> tail

def frame(+keys: B.Keys, writable: Nat, +program: Nat, +value: B.Bytes, +c: H.Creation, +b: H.Budget, transfer: B.Bytes) -> B.Bytes:
  +i = List.length(&2, B.Bytes, keys)
  +compute = Nat.is_lt(0n, H.count(b))
  +n = Nat.add(i, Bool.pick(Nat, compute, 1n, 0n))
  count = Nat.add(H.count(b), Bool.pick(Nat, H.creates(c), 3n, 2n))
  tail = H.instructions(b, i, create(c, transfer))
  ix : B.Bytes = count <> program <> 3n <> 1n <> (1n+program) <> 0n <> 4n <> 4n <> 0n <> 0n <> 0n <> tail
  end = Bool.pick(B.Keys, compute, [H.compute(), value], [value])
  1n <> 0n <> Nat.sub(n, writable) <> n <> B.accounts(keys, B.accounts(end, ix))

def keys(payer: B.Bytes, account: B.Bytes, payment: Payment) -> B.Keys:
  match payment:
    case Sol{to, _}: [payer, account, to, system(), sysvar()]
    case Spl{src, dst, mint, owner, _, _, c}:
      payer <> account <> src <> dst <> mint <> owner <> T.program() <> system() <> sysvar() <> Bool.pick(B.Keys, H.creates(c), [H.associated()], [])

def message(payer: B.Bytes, account: B.Bytes, value: B.Bytes, +payment: Payment, b: H.Budget) -> B.Bytes:
  match payment:
    case Sol{_, units}:
      frame(keys(payer, account, payment), 3n, 3n, value, H.Existing{}, b, I.transfer.bytes(3n, 2n, units, []))
    case Spl{_, _, _, _, units, decimals, c}:
      transfer : B.Bytes = 6n <> 4n <> 2n <> 4n <> 3n <> 0n <> 10n <> 12n <> List.append(&2, Nat, units, [decimals])
      frame(keys(payer, account, payment), 4n, 7n, value, c, b, transfer)

def body(msg: B.Bytes) -> B.Bytes:
  match msg:
    case 1n <> 0n <> _ <> n <> rest: List.drop(&2, Nat, rest, Nat.mul(1n+n, 32n))
    case _: []

# No supported recent instruction has three accounts. The durable rebuild checks the entire instruction.
def marked(ix: B.Bytes) -> Bool:
  match ix:
    case _ <> _ <> 3n <> _: True{}
    case _: False{}

def recent(accounts: P.Accounts, net: String, +msg: B.Bytes, payer: B.Bytes) -> P.Decision:
  Bool.pick(Unit -> P.Decision, marked(body(msg)), _ => Fail{"Expected --nonce ACCOUNT for a durable transfer"}, _ => P.decide(accounts, net, msg, payer))(Unit{})

def mint(msg: B.Bytes) -> B.Bytes: T.key(msg, 132n)
def owner(msg: B.Bytes) -> B.Bytes: T.key(msg, 164n)

def skip(b: H.Budget, xs: B.Bytes) -> B.Bytes:
  match b:
    case H.Default{}: xs
    case H.Limit{_}: List.drop(&2, Nat, xs, 8n)
    case H.Priced{_, _}: List.drop(&2, Nat, xs, 20n)

def creation(xs: B.Bytes) -> H.Creation:
  match xs:
    case 9n <> _ <> _ <> _ <> _ <> _ <> _ <> _ <> 0n <> _: H.Create{}
    case 9n <> _: H.Idempotent{}
    case _: H.Existing{}

def decimals(data: B.Bytes) -> Nat:
  match data:
    case _ <> _ <> _ <> _ <> _ <> _ <> _ <> _ <> n <> _: n
    case _: 256n

def token(src: B.Bytes, dst: B.Bytes, +msg: B.Bytes, xs: B.Bytes, +c: H.Creation) -> Payment:
  +data = List.drop(&2, Nat, xs, 8n+List.length(&2, Nat, create(c, [])))
  Spl{src, dst, mint(msg), owner(msg), List.take(&2, Nat, data, 8n), decimals(data), c}

def read(accounts: P.Accounts, msg: B.Bytes, +xs: B.Bytes) -> Payment:
  match accounts:
    case P.Sol{}: Sol{T.key(msg, 68n), List.drop(&2, Nat, xs, 9n)}
    case P.Spl{src, dst}: token(src, dst, msg, xs, creation(xs))

def accounts(payment: Payment) -> P.Accounts:
  match payment:
    case Sol{_, _}: P.Sol{}
    case Spl{src, dst, _, _, _, _, _}: P.Spl{src, dst}

def embedded(+net: String, +payer: B.Bytes, value: B.Bytes, payment: Payment, b: H.Budget) -> P.Decision:
  match payment:
    case Sol{to, units}: P.decide(P.Sol{}, net, H.native(False{}, b, payer, [M.Transfer{to, units}], value), payer)
    case Spl{+src, +dst, mint, owner, units, decimals, c}:
      t : T.Transfer = T.Checked{payer, src, dst, mint, owner, value, units, decimals}
      P.decide(P.Spl{src, dst}, net, H.token_message(t, c, b), payer)

def facts(+net: String, a: Approved) -> F.Facts:
  match a:
    case Approved{payer, _, _, Sol{to, units}, _, cost, _}: P.native(net, M.address(payer), [M.Transfer{to, units}], cost)
    case Approved{+payer, _, value, Spl{src, dst, mint, owner, units, decimals, _}, _, cost, _}:
      P.spl(net, M.address(payer), T.Checked{payer, src, dst, mint, owner, value, units, decimals}, cost)

def preimage(a: Approved) -> B.Bytes:
  Approved{_, _, _, _, _, _, msg} = a
  msg


def octets(n: Nat, xs: B.Bytes) -> Bool:
  match n xs:
    case 0n Nil{}: True{}
    case 1n+k x <> rest: Nat.is_lt(x, 256n) && octets(k, rest)
    case _ _: False{}

def distinct(xs: B.Keys, +seen: B.Keys) -> Bool:
  match xs:
    case Nil{}: True{}
    case +k <> tail:
      octets(32n, k) && Bool.not(M.contains(seen, k)) && distinct(tail, k <> seen)

def amount(payment: Payment) -> Bool:
  match payment:
    case Sol{_, le}: octets(8n, le)
    case Spl{_, _, _, _, le, n, _}: octets(8n, le) && Nat.is_lt(n, 256n)

def valid(payer: B.Bytes, account: B.Bytes, value: B.Bytes, +payment: Payment, b: H.Budget) -> Bool:
  extra = Bool.pick(B.Keys, Nat.is_lt(0n, H.count(b)), [H.compute()], [])
  octets(32n, value) && amount(payment) && distinct(keys(payer, account, payment), extra)

def accept(result: P.Decision, payer: B.Bytes, account: B.Bytes, value: B.Bytes, payment: Payment, b: H.Budget, msg: B.Bytes) -> Decision:
  match result:
    case Fail{error}: Fail{error}
    case Done{P.Accepted{_, F.Facts{_, _, _, _, _, cost}, _, _}}: Done{Approved{payer, account, value, payment, b, cost, msg}}

def confirm(ok: Bool, net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +payment: Payment, +b: H.Budget, msg: B.Bytes) -> Decision:
  match ok:
    case False{}: Fail{"Invalid durable Solana transfer, nonce account or value"}
    case True{}: accept(embedded(net, payer, value, payment, b), payer, account, value, payment, b, msg)

def check(net: String, +payer: B.Bytes, +account: B.Bytes, +value: B.Bytes, +payment: Payment, +b: H.Budget, +msg: B.Bytes) -> Decision:
  ok = M.same(msg, message(payer, account, value, payment, b)) && valid(payer, account, value, payment, b)
  confirm(ok, net, payer, account, value, payment, b, msg)

def candidate(accounts: P.Accounts, net: String, payer: B.Bytes, account: B.Bytes, value: B.Bytes, +msg: B.Bytes, +xs: B.Bytes) -> Decision:
  +b = H.budget(xs)
  check(net, payer, account, value, read(accounts, msg, skip(b, xs)), b, msg)

def decide(accounts: P.Accounts, net: String, payer: B.Bytes, account: B.Bytes, value: B.Bytes, +msg: B.Bytes) -> Decision:
  +ix = body(msg)
  Bool.pick(Unit -> Decision, marked(ix), _ => candidate(accounts, net, payer, account, value, msg, List.drop(&2, Nat, ix, 11n)), _ => Fail{"Expected a leading nonce advance"})(Unit{})
