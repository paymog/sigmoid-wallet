import Base
import ./build.bend as B
import ./message.bend as M
import ./token.bend as T
import ./shape.bend as H
import ./wire.bend as Wire
import ../decoding.bend as Decode
import ../amount-word.bend as Amount
import ../spend/facts.bend as F
import ../spend/rules.bend as R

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
      total(H.sum(base, account, tip), scope, facts, lines, Policy{tip, account})

def bill(simple: Bool, base: Word(256n), c: H.Creation, b: H.Budget, scope: String, facts: Word(256n) -> F.Facts, lines: Review) -> Decision:
  match simple:
    case True{}: Done{Accepted{scope, facts(base), lines, Plain{}}}
    case False{}: charge(H.surcharge(b), base, H.rent(H.creates(c)), scope, facts, lines)

def finish(+c: H.Creation, +b: H.Budget, scope: String, facts: Word(256n) -> F.Facts, lines: Review) -> Decision:
  bill(H.basic(c, b), H.fee(), c, b, scope, facts, lines)

def rendered(request: Result<&2, &2, String, M.Request>, +net: String, payer: B.Bytes, rows: List<&2, M.Transfer>, b: H.Budget) -> Decision:
  match request:
    case Fail{err}: Fail{err}
    case Done{M.Request{_, _, lines}}:
      finish(H.Existing{}, b, net, cost => native(net, M.address(payer), rows, cost), NativeLines{lines})

def parsed(result: Result<&2, &2, String, List<&2, M.Transfer>>, net: String, msg: B.Bytes, +payer: B.Bytes, b: H.Budget) -> Decision:
  match result:
    case Fail{err}: Fail{err}
    case Done{+rows}: rendered(M.request(msg, payer, rows), net, payer, rows, b)

def reconstructed(ok: Bool, +x: H.Native, net: String, msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match ok:
    case False{}: Fail{"Invalid Solana compute budget"}
    case True{}:
      H.Layout{_, _, _, _, _, b, _, _} = x
      parsed(M.parse(H.plain(x), payer), net, msg, payer, b)

def select(valid: Bool, +x: H.Native, net: String, +msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match valid:
    case False{}: parsed(M.parse(msg, payer), net, msg, payer, H.Default{})
    case True{}: reconstructed(M.same(msg, H.extended(x)), x, net, msg, payer)

def sol(candidate: Maybe<&2, H.Native>, net: String, +msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match candidate:
    case None{}: parsed(M.parse(msg, payer), net, msg, payer, H.Default{})
    case Some{+x}:
      H.Layout{_, ro, n, data, i, _, _, _} = x
      select(H.program(ro, n, data, i), x, net, msg, payer)

def verified(ok: Bool, +net: String, payer: B.Bytes, +t: T.Transfer, c: H.Creation, b: H.Budget) -> Decision:
  match ok:
    case False{}: Fail{"Invalid SPL program, accounts or instruction"}
    case True{}: finish(c, b, net ++ ":spl", cost => spl(net, M.address(payer), t, cost), TokenLines{t})

def token(result: Result<&2, &2, String, H.Fields>, net: String, +msg: B.Bytes, +payer: B.Bytes, source: B.Bytes, dest: B.Bytes) -> Decision:
  match result:
    case Fail{err}: Fail{err}
    case Done{H.Fields{block, units, decimals, +c, +b}}:
      +t : T.Transfer = T.Checked{payer, source, dest, H.mint(msg), H.owner(msg), block, units, decimals}
      verified(M.same(msg, H.token_message(t, c, b)), net, payer, t, c, b)

def decide(accounts: Accounts, net: String, +msg: B.Bytes, +payer: B.Bytes) -> Decision:
  match accounts:
    case Sol{}: sol(H.layout(msg), net, msg, payer)
    case Spl{source, dest}: token(H.fields(msg, payer), net, msg, payer, source, dest)

type Input is Data:
  Packet{token: Bool, message: B.Bytes}

def packet(+text: String) -> Result<&2, &2, String, Input>:
  do Result<&2, &2, String, Input>:
    _: Unit <- M.checked(&2, Unit, Nat.is_le(String.length(text), 1644n), "Solana transaction exceeds 1232 bytes", Unit{})
    +token : Bool = String.starts_with(text, "spl:")
    +raw : B.Bytes <- H.required(B.Bytes, Decode.base64(String.drop(text, Bool.pick(Nat, token, 4n, 0n))), "Invalid base64 Solana transaction")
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
        +i : U32 <- H.required(U32, U32.read(String.take(part, Nat.sub(String.length(part), 1n))), "Invalid Solana path index")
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
