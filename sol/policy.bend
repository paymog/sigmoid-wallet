import Base
import ./build.bend as B
import ./message.bend as M
import ./token.bend as T
import ../amount-word.bend as Amount
import ../spend/facts.bend as F
import ../spend/rules.bend as R
import ../spend/quote.bend as Q
import bend-kit-int@0.2.0.0/int.bend as Int

def fee() -> Word(256n):
  Int.Int.bits(256n, 5000n)

def payment(key: B.Bytes, units: B.Bytes) -> F.Payment:
  F.Payment{M.address(key), Amount.join(64n, 192n, Amount.from_le(8n, units), Word.zero(192n))}

def payments(rows: List<&2, M.Transfer>) -> List<&2, F.Payment>:
  match rows:
    case Nil{}:
      []
    case M.Transfer{key, units} <> rest:
      payment(key, units) <> payments(rest)

def native(+network: String, signer: String, rows: List<&2, M.Transfer>, cost: Word(256n)) -> F.Facts:
  F.Facts{network, signer, R.Transfer{}, network ++ ":native", payments(rows), cost}

def spl(+network: String, signer: String, t: T.Transfer, cost: Word(256n)) -> F.Facts:
  T.Checked{_, _, _, mint, owner, _, units, _} = t
  F.Facts{network, signer, R.Transfer{}, network ++ (":spl:" ++ M.address(mint)), [payment(owner, units)], cost}

def rent165() -> Word(256n):
  Int.Int.bits(256n, 2039280n)

type Budget is Data:
  Default{}
  Limit{units: Word(32n)}
  Priced{units: Word(32n), price: Word(64n)}

def surcharge(b: Budget) -> Maybe<&2, Word(256n)>:
  match b:
    case Priced{limit, price}:
      Q.convert(256n, Amount.join(32n, 224n, limit, Word.zero(224n)), Amount.join(64n, 192n, price, Word.zero(192n)), Int.Int.bits(256n, 1000000n))
    case _:
      Some{Word.zero(256n)}

def rent(create: Bool) -> Word(256n):
  Bool.pick(Unit -> Word(256n), create, _ => rent165(), _ => Word.zero(256n))(Unit{})

def compute() -> B.Bytes:
  [3n,6n,70n,111n,229n,33n,23n,50n,255n,236n,173n,186n,114n,195n,155n,231n,188n,140n,229n,187n,197n,247n,18n,107n,44n,67n,155n,58n,64n,0n,0n,0n]

def associated() -> B.Bytes:
  [140n,151n,37n,143n,78n,36n,137n,241n,187n,61n,16n,41n,20n,142n,13n,131n,11n,90n,19n,153n,218n,255n,16n,132n,4n,142n,123n,216n,219n,233n,248n,89n]

def count(b: Budget) -> Nat:
  match b:
    case Default{}: 0n
    case Limit{_}: 1n
    case Priced{_, _}: 2n

def limit_ix(i: Nat, units: Word(32n), rest: B.Bytes) -> B.Bytes:
  i <> 0n <> 5n <> 2n <> List.append(&2, Nat, List.reverse(&2, Nat, Amount.octets(4n, units, [])), rest)

def instructions(b: Budget, +i: Nat, tail: B.Bytes) -> B.Bytes:
  match b:
    case Default{}: tail
    case Limit{units}: limit_ix(i, units, tail)
    case Priced{units, price}:
      limit_ix(i, units, i <> 0n <> 9n <> 3n <> List.append(&2, Nat, B.little(Int.U64{price}), tail))

def priced(limit: Word(32n), xs: B.Bytes) -> Budget:
  match xs:
    case _ <> 0n <> 9n <> 3n <> rest:
      Priced{limit, Amount.from_le(8n, rest)}
    case _:
      Limit{limit}

# Candidate fields are trusted only after reconstruction of the entire signed message.
def budget(xs: B.Bytes) -> Budget:
  match xs:
    case _ <> 0n <> 5n <> 2n <> a <> b <> c <> d <> rest:
      priced(Amount.from_le(4n, [a,b,c,d]), rest)
    case _:
      Default{}

def prefix(v0: Bool, tail: B.Bytes) -> B.Bytes:
  match v0:
    case True{}: 128n <> tail
    case False{}: tail

type Native is Data:
  Layout{v0: Bool, readonly: Nat, keys: Nat, accounts_block: B.Bytes, program: Nat, budget: Budget, transfers: Nat, tail: B.Bytes}

def header(x: Native, body: B.Bytes) -> B.Bytes:
  Layout{v0, ro, n, data, _, _, _, _} = x
  prefix(v0, 1n <> 0n <> ro <> n <> List.append(&2, Nat, data, body))

def plain(+x: Native) -> B.Bytes:
  Layout{_, _, _, _, _, _, n, tail} = x
  header(x, n <> tail)

def extended(+x: Native) -> B.Bytes:
  Layout{_, _, _, _, i, +b, n, tail} = x
  header(x, Nat.add(count(b), n) <> instructions(b, i, tail))

def program(+ro: Nat, +n: Nat, +data: B.Bytes, +i: Nat) -> Bool:
  Nat.is_eq(List.length(&2, Nat, data), Nat.mul(32n, 1n+n)) &&
    Nat.is_le(Nat.sub(n, ro), i) && Nat.is_lt(i, n) && M.same(T.key(data, Nat.mul(i, 32n)), compute())

def layout.body(v0: Bool, +ro: Nat, +n: Nat, +data: B.Bytes, body: B.Bytes) -> Maybe<&2, Native>:
  match body:
    case +total <> +i <> +rest:
      +b = budget(i <> rest)
      +k = count(b)
      ok = Nat.is_lt(0n, k) && Nat.is_lt(k, total) && Nat.is_lt(total, 128n) && program(ro, n, data, i)
      len = Bool.pick(Nat, Nat.is_eq(k, 1n), 8n, 20n)
      Bool.pick(Unit -> Maybe<&2, Native>, ok, _ => Some{Layout{v0, ro, n, data, i, b, Nat.sub(total, k), List.drop(&2, Nat, i <> rest, len)}}, _ => None{})(Unit{})
    case _:
      None{}

def layout.header(v0: Bool, xs: B.Bytes) -> Maybe<&2, Native>:
  match xs:
    case 1n <> 0n <> ro <> +n <> +rest:
      +size = Nat.mul(32n, 1n+n)
      layout.body(v0, ro, n, List.take(&2, Nat, rest, size), List.drop(&2, Nat, rest, size))
    case _:
      None{}

def layout(+raw: B.Bytes) -> Maybe<&2, Native>:
  match raw:
    case 128n <> tail: layout.header(True{}, tail)
    case _: layout.header(False{}, raw)

type Creation is Data:
  Existing{}
  Create{}
  Idempotent{}

def token_creation(n: Nat, end: Nat, +k: Nat) -> Creation:
  match n:
    case 7n: Existing{}
    case _:
      budget_len = Bool.pick(Nat, Nat.is_eq(k, 2n), 20n, Nat.mul(8n, k))
      size = Nat.add(Nat.mul(32n, n), Nat.add(63n, budget_len))
      Bool.pick(Creation, Nat.is_eq(end, size), Create{}, Idempotent{})

def creates(c: Creation) -> Bool:
  match c:
    case Existing{}: False{}
    case _: True{}

def creation(c: Creation, tail: B.Bytes) -> B.Bytes:
  match c:
    case Existing{}: tail
    case Create{}: 7n <> 6n <> 0n <> 2n <> 4n <> 3n <> 6n <> 5n <> 0n <> tail
    case Idempotent{}: 7n <> 6n <> 0n <> 2n <> 4n <> 3n <> 6n <> 5n <> 1n <> 1n <> tail

def token_message(t: T.Transfer, +c: Creation, +b: Budget) -> B.Bytes:
  T.Checked{payer, source, dest, mint, owner, block, units, decimals} = t
  +index = Bool.pick(Nat, creates(c), 8n, 6n)
  +has = Nat.is_lt(0n, count(b))
  +n = Nat.add(index, Bool.pick(Nat, has, 1n, 0n))
  transfer : B.Bytes = 5n <> 4n <> 1n <> 3n <> 2n <> 0n <> 10n <> 12n <> List.append(&2, Nat, units, [decimals])
  ix : B.Bytes = Nat.add(count(b), Bool.pick(Nat, creates(c), 2n, 1n)) <> instructions(b, index, creation(c, transfer))
  programs = Bool.pick(Unit -> B.Bytes, creates(c), _ => List.append(&2, Nat, List.replicate(Nat, 32n, 0n), associated()), _ => [])(Unit{})
  keys = List.append(&2, Nat, programs, Bool.pick(Unit -> B.Bytes, has, _ => compute(), _ => [])(Unit{}))
  tail = List.append(&2, Nat, T.program(), List.append(&2, Nat, keys, List.append(&2, Nat, block, ix)))
  1n <> 0n <> Nat.sub(n, 3n) <> n <> List.append(&2, Nat, payer, List.append(&2, Nat, source, List.append(&2, Nat, dest, List.append(&2, Nat, mint, List.append(&2, Nat, owner, tail)))))
