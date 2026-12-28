import Base
import ../amount-ratio.bend as Ratio
import ./build.bend as B
import ./message.bend as M
import ./token.bend as T
import ./asset.bend as Asset
import ../amount-word.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int

def fee() -> Word(256n):
  Int.Int.bits(256n, 5000n)

def rent165() -> Word(256n):
  Int.Int.bits(256n, 2039280n)

type Budget is Data:
  Default{}
  Limit{units: Word(32n)}
  Priced{units: Word(32n), price: Word(64n)}

def rent(create: Bool) -> Word(256n):
  Bool.pick(Unit -> Word(256n), create, _ => rent165(), _ => Word.zero(256n))(Unit{})

def surcharge(b: Budget) -> Maybe<&2, Word(256n)>:
  match b:
    case Priced{limit, price}:
      Ratio.convert(256n, Amount.join(32n, 224n, limit, Word.zero(224n)), Amount.join(64n, 192n, price, Word.zero(192n)), Int.Int.bits(256n, 1000000n))
    case _:
      Some{Word.zero(256n)}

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

def priced(+limit: Word(32n), xs: B.Bytes) -> Budget:
  match xs:
    case _ <> 0n <> size <> tag <> rest:
      Bool.pick(Unit -> Budget, Nat.is_eq(size, 9n) && Nat.is_eq(tag, 3n),
        _ => Priced{limit, Amount.from_le(8n, rest)}, _ => Limit{limit})(Unit{})
    case _:
      Limit{limit}

# Candidate fields are trusted only after reconstruction of the entire signed message.
def budget(xs: B.Bytes) -> Budget:
  match xs:
    case _ <> 0n <> size <> tag <> a <> b <> c <> d <> rest:
      Bool.pick(Unit -> Budget, Nat.is_eq(size, 5n) && Nat.is_eq(tag, 2n),
        _ => priced(Amount.from_le(4n, [a,b,c,d]), rest), _ => Default{})(Unit{})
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
      ok = Nat.is_lt(0n, k) && Nat.is_lt(k, total) && Nat.is_lt(total, 128n)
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

def layout(raw: B.Bytes) -> Maybe<&2, Native>:
  M.version(Maybe<&2, Native>, raw, layout.header)

type Creation is Data:
  Existing{}
  Create{}
  Idempotent{}

def token_creation(n: Nat, end: Nat, +k: Nat) -> Creation:
  match n:
    case 7n: Existing{}
    case _:
      budget_len = Bool.pick(Nat, Nat.is_eq(k, 2n), 20n, Nat.mul(8n, k))
      size = Nat.add(Nat.mul(Nat.sub(n, 5n), 32n), Nat.add(59n, budget_len))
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

def token_tail(block: B.Bytes, units: B.Bytes, decimals: Nat, +c: Creation, +b: Budget, index: Nat, has: Bool) -> B.Bytes:
  transfer : B.Bytes = 5n <> 4n <> 1n <> 3n <> 2n <> 0n <> 10n <> 12n <> List.append(&2, Nat, units, [decimals])
  ix : B.Bytes = Nat.add(count(b), Bool.pick(Nat, creates(c), 2n, 1n)) <> instructions(b, index, creation(c, transfer))
  programs = Bool.pick(Unit -> B.Bytes, creates(c), _ => List.append(&2, Nat, List.replicate(Nat, 32n, 0n), associated()), _ => [])(Unit{})
  keys = List.append(&2, Nat, programs, Bool.pick(Unit -> B.Bytes, has, _ => compute(), _ => [])(Unit{}))
  List.append(&2, Nat, T.program(), List.append(&2, Nat, keys, List.append(&2, Nat, block, ix)))

def token_message(t: T.Transfer, +c: Creation, +b: Budget) -> B.Bytes:
  T.Checked{payer, source, dest, mint, owner, block, units, decimals} = t
  +index = Bool.pick(Nat, creates(c), 8n, 6n)
  +has = Nat.is_lt(0n, count(b))
  +n = Nat.add(index, Bool.pick(Nat, has, 1n, 0n))
  tail = token_tail(block, units, decimals, c, b, index, has)
  1n <> 0n <> Nat.sub(n, 3n) <> n <> List.append(&2, Nat, payer, List.append(&2, Nat, source, List.append(&2, Nat, dest, List.append(&2, Nat, mint, List.append(&2, Nat, owner, tail)))))

def mint(msg: B.Bytes) -> B.Bytes:
  T.key(msg, 100n)

def owner(msg: B.Bytes) -> B.Bytes:
  T.key(msg, 132n)

type Fields is Data:
  Fields{block: B.Bytes, units: B.Bytes, decimals: Nat, creation: Creation, budget: Budget}

def required(-A: Data, m: Maybe<&2, A>, error: String) -> Result<&2, &2, String, A>:
  match m:
    case Some{x}: Done{x}
    case None{}: Fail{error}

def validate(payer: B.Bytes, owner: B.Bytes, +units: B.Bytes, block: B.Bytes, decimals: Nat, c: Creation, b: Budget) -> Result<&2, &2, String, Fields>:
  do Result<&2, &2, String, Fields>:
    _: Unit <- M.checked(&2, Unit, Bool.not(M.same(payer, owner)) && Bool.not(Int.U64.is_zero(M.amount.word(units))), "Invalid token recipient or amount", Unit{})
    _: Unit <- M.checked(&2, Unit, String.eq(M.address(T.program()), Asset.program()), "Invalid SPL program", Unit{})
    return Fields{block, units, decimals, c, b}

# Offsets below start after the header and the five fixed account keys.
def suffix(+xs: B.Bytes, index: Maybe<&2, Nat>, +end: Nat) -> Result<&2, &2, String, Fields>:
  do Result<&2, &2, String, Fields>:
    _: Unit <- M.checked(&2, Unit, Nat.is_le(82n, end), "Expected a single SPL TransferChecked", Unit{})
    +n : Nat <- required(Nat, index, "Missing SPL accounts")
    +small : Bool = Nat.is_eq(end, 82n)
    _: Unit <- M.checked(&2, Unit, small || (Nat.is_le(7n, n) && Nat.is_le(n, 9n)), "Expected a single SPL TransferChecked", Unit{})
    +block : Nat = Bool.pick(Nat, small, 32n, Nat.mul(Nat.sub(n, 5n), 32n))
    decimals : Nat <- required(Nat, List.get(&2, Nat, xs, Nat.sub(end, 1n)), "Missing decimals")
    units : B.Bytes = List.take(&2, Nat, List.drop(&2, Nat, xs, Nat.sub(end, 9n)), 8n)
    +b : Budget = Bool.pick(Unit -> Budget, small, _ => Default{}, _ => budget(List.drop(&2, Nat, xs, 33n+block)))(Unit{})
    c : Creation = Bool.pick(Creation, small, Existing{}, token_creation(n, end, count(b)))
    return Fields{T.key(xs, block), units, decimals, c, b}

def checked(result: Result<&2, &2, String, Fields>, payer: B.Bytes, owner: B.Bytes) -> Result<&2, &2, String, Fields>:
  match result:
    case Fail{err}: Fail{err}
    case Done{Fields{block, units, decimals, c, b}}: validate(payer, owner, units, block, decimals, c, b)

def fields(+msg: B.Bytes, payer: B.Bytes) -> Result<&2, &2, String, Fields>:
  +xs = List.drop(&2, Nat, msg, 164n)
  checked(suffix(xs, List.get(&2, Nat, msg, 3n), List.length(&2, Nat, xs)), payer, owner(msg))

def basic(c: Creation, b: Budget) -> Bool:
  match c b:
    case Existing{} Default{}: True{}
    case _ _: False{}

def sum(base: Word(256n), account: Word(256n), tip: Word(256n)) -> Maybe<&2, Word(256n)>:
  do Maybe<&2, Word(256n)>:
    extra : Word(256n) <- Int.Int.checked(256n, Int.Int.add_ov(256n, False{}, account, tip))
    Int.Int.checked(256n, Int.Int.add_ov(256n, False{}, base, extra))

type Fees is Data:
  Fees{priority: Word(256n), rent: Word(256n), total: Word(256n)}

def charge(m: Maybe<&2, Word(256n)>, +account: Word(256n)) -> Maybe<&2, Fees>:
  do Maybe<&2, Fees>:
    +tip : Word(256n) <- m
    total : Word(256n) <- sum(fee(), account, tip)
    return Fees{tip, account, total}

def invoice(simple: Bool, c: Creation, b: Budget) -> Maybe<&2, Fees>:
  match simple:
    case True{}: Some{Fees{Word.zero(256n), Word.zero(256n), fee()}}
    case False{}: charge(surcharge(b), rent(creates(c)))

def fees(+c: Creation, +b: Budget) -> Maybe<&2, Fees>:
  invoice(basic(c, b), c, b)

def native(+v0: Bool, +b: Budget, payer: B.Bytes, +rows: B.Rows, hash: B.Bytes) -> B.Bytes:
  +keys = B.recipients(rows)
  +system : Nat = 1n+List.length(&2, B.Bytes, keys)
  +has = Nat.is_lt(0n, count(b))
  +ro = Bool.pick(Nat, has, 2n, 1n)
  programs = List.append(&2, Nat, List.replicate(Nat, 32n, 0n), Bool.pick(Unit -> B.Bytes, has, _ => compute(), _ => [])(Unit{}))
  data = List.append(&2, Nat, payer, B.accounts(keys, List.append(&2, Nat, programs, hash)))
  tail = B.transfers(rows, keys, system, Bool.pick(B.Bytes, v0, [0n], []))
  extended(Layout{v0, ro, Nat.add(system, ro), data, 1n+system, b, List.length(&2, M.Transfer, rows), tail})

def header_block(body: B.Bytes) -> B.Bytes:
  match body:
    case _ <> _ <> _ <> n <> data: T.key(data, Nat.mul(n, 32n))
    case _: []

def block(msg: B.Bytes) -> B.Bytes:
  M.version(B.Bytes, msg, _ => header_block)

def canonical(msg: B.Bytes, payer: B.Bytes, rows: B.Rows, b: Budget) -> B.Bytes:
  M.version(B.Bytes, msg, v0 => body => native(v0, b, payer, rows, header_block(body)))
