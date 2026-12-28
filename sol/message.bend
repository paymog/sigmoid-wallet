import Base
import ./address.bend as Address
import ../amount-word.bend as Amount
import bend-kit-int@0.2.0.0/int.bend as Int

type Transfer is Data:
  Transfer{destination: List<&2, Nat>, amount: List<&2, Nat>}

type Accounts is Data:
  Accounts{keys: List<&2, List<&2, Nat>>, rest: List<&2, Nat>}

type Span is Data:
  Span{prefix: List<&2, Nat>, rest: List<&2, Nat>}

type Request is Data:
  Request{message: List<&2, Nat>, payer: String, lines: List<&2, String>}

def address(key: List<&2, Nat>) -> String:
  Address.encode(key)

def header_hash(xs: List<&2, Nat>) -> String:
  match xs:
    case Con{_, Con{_, Con{_, Con{n, tail}}}}:
      address(List.take(&2, Nat, List.drop(&2, Nat, tail, Nat.mul(n, 32n)), 32n))
    case _:
      ""

def version(-A: Data, +xs: List<&2, Nat>, next: Bool -> List<&2, Nat> -> A) -> A:
  match xs:
    case Nil{}: next(False{}, [])
    case tag <> tail:
      +v0 = Nat.is_eq(tag, 128n)
      next(v0, Bool.pick(List<&2, Nat>, v0, tail, xs))

def recent_hash(xs: List<&2, Nat>) -> String:
  version(String, xs, _ => header_hash)

def bind_hash(-A: Type, request: Request, hash: String, reject: Unit -> A, next: List<&2, Nat> -> String -> List<&2, String> -> A) -> A:
  Request{+message, payer, lines} = request
  Bool.pick(Unit -> A, String.eq(recent_hash(message), hash), _ => next(message, payer, lines), reject)(Unit{})

def amount.word(xs: List<&2, Nat>) -> Int.U64:
  Amount.le64(xs)

def line(text: String, le: List<&2, Nat>) -> String:
  text ++ "  " ++ Amount.show(amount.word(le)) ++ " lamports"

def lines.cons(head: String, tail: Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match tail:
    case None{}:
      None{}
    case Some{rest}:
      Some{head <> rest}

def lines.next(addr: Maybe<&2, String>, le: List<&2, Nat>, rest: Unit -> Maybe<&2, List<&2, String>>) -> Maybe<&2, List<&2, String>>:
  match addr:
    case None{}:
      None{}
    case Some{text}:
      lines.cons(line(text, le), rest(Unit{}))

def lines(xs: List<&2, Transfer>) -> Maybe<&2, List<&2, String>>:
  match xs:
    case Nil{}:
      Some{[]}
    case Con{Transfer{dest, le}, rest}:
      lines.next(Address.render(dest), le, _ => lines(rest))

def same(a: List<&2, Nat>, b: List<&2, Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Bool.and(Nat.is_eq(x, y), same(xs, ys))
    case _ _:
      False{}

def contains(keys: List<&2, List<&2, Nat>>, +key: List<&2, Nat>) -> Bool:
  match keys:
    case Nil{}:
      False{}
    case Con{k, rest}:
      Bool.or(same(k, key), contains(rest, key))

def checked(a, -A: Kind(a), ok: Bool, error: String, value: A) -> Result<&2, a, String, A>:
  match ok:
    case True{}:
      Done{value}
    case False{}:
      Fail{error}

def window.prepend(n: Nat, r: Result<&2, &2, String, Span>) -> Result<&2, &2, String, Span>:
  match r:
    case Fail{err}:
      Fail{err}
    case Done{Span{prefix, rest}}:
      Done{Span{n <> prefix, rest}}

def window(n: Nat, xs: List<&2, Nat>) -> Result<&2, &2, String, Span>:
  match n xs:
    case 0n rest:
      Done{Span{[], rest}}
    case 1n+_ Nil{}:
      Fail{"Truncated Solana accounts or blockhash"}
    case 1n+p Con{h, rest}:
      window.prepend(h, window(p, rest))

def span.prefix(w: Span) -> List<&2, Nat>:
  Span{prefix, _} = w
  prefix

def span.rest(w: Span) -> List<&2, Nat>:
  Span{_, rest} = w
  rest

def accounts.prepend(key: List<&2, Nat>, r: Result<&2, &2, String, Accounts>) -> Result<&2, &2, String, Accounts>:
  match r:
    case Fail{err}:
      Fail{err}
    case Done{Accounts{keys, rest}}:
      Done{Accounts{key <> keys, rest}}

def accounts(n: Nat, xs: List<&2, Nat>, +seen: List<&2, List<&2, Nat>>) -> Result<&2, &2, String, Accounts>:
  match n:
    case 0n:
      Done{Accounts{[], xs}}
    case 1n+p:
      do Result<&2, &2, String, Accounts>:
        +w : Span <- window(32n, xs)
        +key : List<&2, Nat> = span.prefix(w)
        _: Unit <- checked(&2, Unit, Bool.not(contains(seen, key)), "Duplicate Solana account", Unit{})
        accounts.prepend(key, accounts(p, span.rest(w), key <> seen))

def finish(v0: Bool, rest: List<&2, Nat>) -> Result<&2, &2, String, List<&2, Transfer>>:
  match v0 rest:
    case True{} Con{0n, Nil{}}:
      Done{[]}
    case False{} Nil{}:
      Done{[]}
    case True{} _:
      Fail{"Solana address lookups are not supported; expected an empty lookup list"}
    case False{} _:
      Fail{"Trailing Solana message bytes"}

def resolve.destination(ok: Bool, lookup: Maybe<&2, List<&2, Nat>>) -> Result<&2, &2, String, List<&2, Nat>>:
  match ok lookup:
    case False{} _:
      Fail{"Invalid Solana transfer destination"}
    case True{} None{}:
      Fail{"Invalid Solana destination index"}
    case True{} Some{key}:
      Done{key}

def resolve.program(ok: Bool, +keys: List<&2, List<&2, Nat>>, +writable: Nat, +dest: Nat) -> Result<&2, &2, String, List<&2, Nat>>:
  match ok:
    case False{}:
      Fail{"Unknown Solana program"}
    case True{}:
      resolve.destination(Nat.is_lt(dest, writable), List.get(&2, List<&2, Nat>, keys, dest))

def resolve.readonly(ok: Bool, pid: Maybe<&2, List<&2, Nat>>, keys: List<&2, List<&2, Nat>>, writable: Nat, dest: Nat) -> Result<&2, &2, String, List<&2, Nat>>:
  match ok pid:
    case False{} _:
      Fail{"Solana System Program must be readonly"}
    case True{} None{}:
      Fail{"Invalid Solana program index"}
    case True{} Some{key}:
      resolve.program(same(key, List.replicate(Nat, 32n, 0n)), keys, writable, dest)

def resolve(+keys: List<&2, List<&2, Nat>>, +writable: Nat, +program: Nat, dest: Nat) -> Result<&2, &2, String, List<&2, Nat>>:
  resolve.readonly(Nat.is_le(writable, program), List.get(&2, List<&2, Nat>, keys, program), keys, writable, dest)

def prepend(row: Transfer, r: Result<&2, &2, String, List<&2, Transfer>>) -> Result<&2, &2, String, List<&2, Transfer>>:
  match r:
    case Fail{err}:
      Fail{err}
    case Done{rows}:
      Done{row <> rows}

def instructions(n: Nat, xs: List<&2, Nat>, +keys: List<&2, List<&2, Nat>>, +writable: Nat, +v0: Bool) -> Result<&2, &2, String, List<&2, Transfer>>:
  match n xs:
    case 0n rest:
      finish(v0, rest)
    case 1n+p Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, tail}}}}}}}}}}}}}}}}}:
      do Result<&2, &2, String, List<&2, Transfer>>:
        key : List<&2, Nat> <- resolve(keys, writable, program, dest)
        prepend(Transfer{key, [a, b, c, d, e, f, g, h]}, instructions(p, tail, keys, writable, v0))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, _}}}}}}}}}:
      do Result<&2, &2, String, List<&2, Transfer>>:
        _: List<&2, Nat> <- resolve(keys, writable, program, dest)
        Fail{"Truncated Solana transfer amount"}
    case _ _:
      Fail{"Expected a native SOL System Program transfer from the fee payer"}

def body(xs: List<&2, Nat>, keys: List<&2, List<&2, Nat>>, writable: Nat, v0: Bool) -> Result<&2, &2, String, List<&2, Transfer>>:
  match xs:
    case Nil{}:
      Fail{"Missing Solana instruction count"}
    case Con{+n, tail}:
      do Result<&2, &2, String, List<&2, Transfer>>:
        _: Unit <- checked(&2, Unit, Bool.and(Nat.is_lt(0n, n), Nat.is_lt(n, 128n)), "Invalid Solana instruction count", Unit{})
        instructions(n, tail, keys, writable, v0)

def account.tail(parts: Accounts, payer: List<&2, Nat>, writable: Nat, v0: Bool) -> Result<&2, &2, String, List<&2, Transfer>>:
  Accounts{keys, rest} = parts
  do Result<&2, &2, String, List<&2, Transfer>>:
    w : Span <- window(32n, rest)
    body(span.rest(w), payer <> keys, writable, v0)

def header.fields(tail: List<&2, Nat>, payer: List<&2, Nat>, +n: Nat, readonly: Nat, v0: Bool) -> Result<&2, &2, String, List<&2, Transfer>>:
  do Result<&2, &2, String, List<&2, Transfer>>:
    +w : Span <- window(32n, tail)
    +first : List<&2, Nat> = span.prefix(w)
    _: Unit <- checked(&2, Unit, same(first, payer), "Solana fee payer does not match the derived key", Unit{})
    parts : Accounts <- accounts(Nat.sub(n, 1n), span.rest(w), [first])
    account.tail(parts, first, Nat.sub(n, readonly), v0)

def header.sized(+tail: List<&2, Nat>, payer: List<&2, Nat>, +n: Nat, readonly: Nat, v0: Bool) -> Result<&2, &2, String, List<&2, Transfer>>:
  do Result<&2, &2, String, List<&2, Transfer>>:
    _: Unit <- checked(&2, Unit, Nat.is_le(Nat.mul(32n, Nat.add(n, 1n)), List.length(&2, Nat, tail)), "Truncated Solana accounts or blockhash", Unit{})
    header.fields(tail, payer, n, readonly, v0)

def header(xs: List<&2, Nat>, payer: List<&2, Nat>, v0: Bool) -> Result<&2, &2, String, List<&2, Transfer>>:
  match xs:
    case Con{1n, Con{0n, Con{+readonly, Con{+n, +tail}}}}:
      do Result<&2, &2, String, List<&2, Transfer>>:
        _: Unit <- checked(&2, Unit, Bool.and(Nat.is_lt(0n, readonly), Bool.and(Nat.is_lt(readonly, n), Nat.is_lt(n, 128n))), "Invalid Solana account header", Unit{})
        header.sized(tail, payer, n, readonly, v0)
    case _:
      Fail{"Expected the fee payer as the sole writable Solana signer"}

def parse.version(v0: Bool, xs: List<&2, Nat>, tail: List<&2, Nat>, payer: List<&2, Nat>) -> Result<&2, &2, String, List<&2, Transfer>>:
  match v0:
    case True{}:
      header(tail, payer, True{})
    case False{}:
      header(xs, payer, False{})

def parse(xs: List<&2, Nat>, payer: List<&2, Nat>) -> Result<&2, &2, String, List<&2, Transfer>>:
  match xs:
    case Nil{}:
      Fail{"Expected the fee payer as the sole writable Solana signer"}
    case Con{+tag, +tail}:
      parse.version(Nat.is_eq(tag, 128n), tag <> tail, tail, payer)

def request.lines(xs: List<&2, Nat>, payer: String, review: Maybe<&2, List<&2, String>>) -> Result<&2, &2, String, Request>:
  match review:
    case None{}:
      Fail{"Solana recipient address did not round trip"}
    case Some{ls}:
      Done{Request{xs, payer, ls}}

def request.signer(xs: List<&2, Nat>, payer: Maybe<&2, String>, rows: List<&2, Transfer>) -> Result<&2, &2, String, Request>:
  match payer:
    case None{}:
      Fail{"Solana payer address did not round trip"}
    case Some{text}:
      request.lines(xs, text, lines(rows))

def request(xs: List<&2, Nat>, payer: List<&2, Nat>, rows: List<&2, Transfer>) -> Result<&2, &2, String, Request>:
  request.signer(xs, Address.render(payer), rows)

def prepare(+xs: List<&2, Nat>, +payer: List<&2, Nat>) -> Result<&2, &2, String, Request>:
  do Result<&2, &2, String, Request>:
    transfers : List<&2, Transfer> <- parse(xs, payer)
    request(xs, payer, transfers)
