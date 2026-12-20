import Base
import ./build.bend as B
import ./message.bend as M
import ./token.bend as T
import ./asset.bend as Asset
import ./wire.bend as Wire
import ../decoding.bend as Decode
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

type Accounts is Data:
  Sol{}
  Spl{source: B.Bytes, destination: B.Bytes}

type Extra is Data:
  Plain{}
  Policy{tip: Word(256n), rent: Word(256n)}

type Review is Data:
  NativeLines{lines: List<&2, String>}
  TokenLines{transfer: T.Transfer}

def lines(review: Review) -> List<&2, String>:
  match review:
    case NativeLines{ls}: ls
    case TokenLines{t}: T.lines(t)

type Accepted is Data:
  Accepted{scope: String, facts: F.Facts, review: Review, extra: Extra}

def Decision() -> Data:
  Result<&2, &2, String, Accepted>

def total(result: Maybe<&2, Word(256n)>, scope: String, facts: Word(256n) -> F.Facts, lines: Review, extra: Extra) -> Decision:
  match result:
    case None{}: Fail{"Solana fee overflow"}
    case Some{cost}: Done{Accepted{scope, facts(cost), lines, extra}}

def charge(result: Maybe<&2, Word(256n)>, base: Word(256n), +account: Word(256n), scope: String, facts: Word(256n) -> F.Facts, lines: Review) -> Decision:
  match result:
    case None{}: Fail{"Solana priority fee overflow"}
    case Some{+tip}:
      total(F.add(base, F.add(account, Some{tip})), scope, facts, lines, Policy{tip, account})

def basic(c: Creation, b: Budget) -> Bool:
  match c b:
    case Existing{} Default{}: True{}
    case _ _: False{}

def bill(simple: Bool, base: Word(256n), c: Creation, b: Budget, scope: String, facts: Word(256n) -> F.Facts, lines: Review) -> Decision:
  match simple:
    case True{}: Done{Accepted{scope, facts(base), lines, Plain{}}}
    case False{}: charge(surcharge(b), base, rent(creates(c)), scope, facts, lines)

def finish(+c: Creation, +b: Budget, scope: String, facts: Word(256n) -> F.Facts, lines: Review) -> Decision:
  bill(basic(c, b), fee(), c, b, scope, facts, lines)

def rendered(request: Result<&2, &2, String, M.Request>, +net: String, payer: B.Bytes, rows: List<&2, M.Transfer>, b: Budget) -> Decision:
  match request:
    case Fail{err}: Fail{err}
    case Done{M.Request{_, _, lines}}:
      finish(Existing{}, b, net, cost => native(net, M.address(payer), rows, cost), NativeLines{lines})

def parsed(result: Result<&2, &2, String, List<&2, M.Transfer>>, net: String, msg: B.Bytes, +payer: B.Bytes, b: Budget) -> Decision:
  match result:
    case Fail{err}: Fail{err}
    case Done{+rows}: rendered(M.request(msg, payer, rows), net, payer, rows, b)

def reconstructed(ok: Bool, +x: Native, net: String, msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match ok:
    case False{}: Fail{"Invalid Solana compute budget"}
    case True{}:
      Layout{_, _, _, _, _, b, _, _} = x
      parsed(M.parse(plain(x), payer), net, msg, payer, b)

def select(valid: Bool, +x: Native, net: String, +msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match valid:
    case False{}: parsed(M.parse(msg, payer), net, msg, payer, Default{})
    case True{}: reconstructed(M.same(msg, extended(x)), x, net, msg, payer)

def sol(candidate: Maybe<&2, Native>, net: String, +msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match candidate:
    case None{}: parsed(M.parse(msg, payer), net, msg, payer, Default{})
    case Some{+x}:
      Layout{_, ro, n, data, i, _, _, _} = x
      select(program(ro, n, data, i), x, net, msg, payer)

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

def fields(+msg: B.Bytes, +payer: B.Bytes, +end: Nat) -> Result<&2, &2, String, Fields>:
  do Result<&2, &2, String, Fields>:
    _: Unit <- M.checked(&2, Unit, Nat.is_le(246n, end), "Expected a single SPL TransferChecked", Unit{})
    +n : Nat <- required(Nat, List.get(&2, Nat, msg, 3n), "Missing SPL accounts")
    +small : Bool = Nat.is_eq(end, 246n)
    _: Unit <- M.checked(&2, Unit, small || (Nat.is_le(7n, n) && Nat.is_le(n, 9n)), "Expected a single SPL TransferChecked", Unit{})
    +block : Nat = Bool.pick(Nat, small, 196n, Nat.add(4n, Nat.mul(n, 32n)))
    decimals : Nat <- required(Nat, List.get(&2, Nat, msg, Nat.sub(end, 1n)), "Missing decimals")
    +units : B.Bytes = List.take(&2, Nat, List.drop(&2, Nat, msg, Nat.sub(end, 9n)), 8n)
    _: Unit <- M.checked(&2, Unit, Bool.not(M.same(payer, owner(msg))) && Bool.not(Int.U64.is_zero(M.amount.word(units))), "Invalid token recipient or amount", Unit{})
    _: Unit <- M.checked(&2, Unit, String.eq(M.address(T.program()), Asset.program()), "Invalid SPL program", Unit{})
    +b : Budget = Bool.pick(Unit -> Budget, small, _ => Default{}, _ => budget(List.drop(&2, Nat, msg, 33n+block)))(Unit{})
    c : Creation = Bool.pick(Creation, small, Existing{}, token_creation(n, end, count(b)))
    return Fields{T.key(msg, block), units, decimals, c, b}

def verified(ok: Bool, +net: String, payer: B.Bytes, +t: T.Transfer, c: Creation, b: Budget) -> Decision:
  match ok:
    case False{}: Fail{"Invalid SPL program, accounts or instruction"}
    case True{}: finish(c, b, net ++ ":spl", cost => spl(net, M.address(payer), t, cost), TokenLines{t})

def token(result: Result<&2, &2, String, Fields>, net: String, +msg: B.Bytes, +payer: B.Bytes, source: B.Bytes, dest: B.Bytes) -> Decision:
  match result:
    case Fail{err}: Fail{err}
    case Done{Fields{block, units, decimals, +c, +b}}:
      +t : T.Transfer = T.Checked{payer, source, dest, mint(msg), owner(msg), block, units, decimals}
      verified(M.same(msg, token_message(t, c, b)), net, payer, t, c, b)

def decide(accounts: Accounts, net: String, +msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match accounts:
    case Sol{}: sol(layout(msg), net, msg, payer)
    case Spl{source, dest}: token(fields(msg, payer, List.length(&2, Nat, msg)), net, msg, payer, source, dest)

type Input is Data:
  Packet{token: Bool, message: B.Bytes}

def packet(+text: String) -> Result<&2, &2, String, Input>:
  do Result<&2, &2, String, Input>:
    _: Unit <- M.checked(&2, Unit, Nat.is_le(String.length(text), 1644n), "Solana transaction exceeds 1232 bytes", Unit{})
    +token : Bool = String.starts_with(text, "spl:")
    +raw : B.Bytes <- required(B.Bytes, Decode.base64(String.drop(text, Bool.pick(Nat, token, 4n, 0n))), "Invalid base64 Solana transaction")
    _: Unit <- M.checked(&2, Unit, Nat.is_le(List.length(&2, Nat, raw), 1232n), "Solana transaction exceeds 1232 bytes", Unit{})
    message : B.Bytes <- Wire.unsigned(raw)
    return Packet{token, message}

def hash_size(+hash: String) -> Bool:
  Nat.is_le(32n, String.length(hash)) && Nat.is_le(String.length(hash), 44n)

def indices(parts: List<&2, String>) -> Result<&2, &2, String, List<&2, U32>>:
  match parts:
    case Nil{}: Done{[]}
    case Con{+part, rest}:
      do Result<&2, &2, String, List<&2, U32>>:
        +i : U32 <- required(U32, U32.read(String.take(part, Nat.sub(String.length(part), 1n))), "Invalid Solana path index")
        _: Unit <- M.checked(&2, Unit, Bool.and(U32.is_lt(i, 2147483648), String.eq(part, U32.show(i) ++ "'")), "Expected canonical hardened Solana path index", Unit{})
        tail : List<&2, U32> <- indices(rest)
        return i <> tail

def path_indices(parts: List<&2, String>) -> Result<&2, &2, String, List<&2, U32>>:
  match parts:
    case Con{"m", Con{"44'", Con{"501'", Con{a, Nil{}}}}}:
      indices(["44'", "501'", a])
    case Con{"m", Con{"44'", Con{"501'", Con{a, Con{b, Nil{}}}}}}:
      indices(["44'", "501'", a, b])
    case _:
      Fail{"Expected m/44'/501'/account' or m/44'/501'/account'/change'"}
