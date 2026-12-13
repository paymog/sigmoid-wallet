import Base
import ./message.bend as M
import ./intent.bend as I
import ./account-proof.bend as A
import ./address.bend as Address
import bend-kit-int@0.2.0.0/int.bend as Int

def holds(P: List<&2, M.Transfer> -> Type, result: Result<&2, &2, String, List<&2, M.Transfer>>) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{rows}:
      P(rows)

def body(-xs: List<&2, Nat>, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool, rows: List<&2, M.Transfer>) -> Type:
  &n: Nat -> &tail: List<&2, Nat> ->
    {xs == n <> tail : List<&2, Nat>} &
    {Bool.and(Nat.is_lt(0n, n), Nat.is_lt(n, 128n)) == True{} : Bool} &
    I.transfers(rows, n, tail, keys, writable, v0)

def after.accounts(-before_hash: List<&2, Nat>, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool, rows: List<&2, M.Transfer>) -> Type:
  &hash: List<&2, Nat> -> &payload: List<&2, Nat> ->
    A.span(32n, before_hash, hash, payload) & body(payload, keys, writable, v0, rows)

def after.payer(-xs: List<&2, Nat>, -payer: List<&2, Nat>, -n: Nat, -readonly: Nat, -v0: Bool, rows: List<&2, M.Transfer>) -> Type:
  &keys: List<&2, List<&2, Nat>> -> &before_hash: List<&2, Nat> ->
    A.layout(keys, Nat.sub(n, 1n), xs, before_hash, [payer]) & after.accounts(before_hash, payer <> keys, Nat.sub(n, readonly), v0, rows)

def fields(-xs: List<&2, Nat>, -payer: List<&2, Nat>, -n: Nat, -readonly: Nat, -v0: Bool, rows: List<&2, M.Transfer>) -> Type:
  &rest: List<&2, Nat> -> A.span(32n, xs, payer, rest) & after.payer(rest, payer, n, readonly, v0, rows)

def header(-xs: List<&2, Nat>, -payer: List<&2, Nat>, -v0: Bool, rows: List<&2, M.Transfer>) -> Type:
  &readonly: Nat -> &n: Nat -> &tail: List<&2, Nat> ->
    {xs == 1n <> 0n <> readonly <> n <> tail : List<&2, Nat>} &
    {Bool.and(Nat.is_lt(0n, readonly), Bool.and(Nat.is_lt(readonly, n), Nat.is_lt(n, 128n))) == True{} : Bool} &
    fields(tail, payer, n, readonly, v0, rows)

def prefix(v0: Bool, header: List<&2, Nat>) -> List<&2, Nat>:
  match v0:
    case False{}:
      header
    case True{}:
      128n <> header

def message(-xs: List<&2, Nat>, -payer: List<&2, Nat>, rows: List<&2, M.Transfer>) -> Type:
  &v0: Bool -> &header_bytes: List<&2, Nat> ->
    {xs == prefix(v0, header_bytes) : List<&2, Nat>} & header(header_bytes, payer, v0, rows)

# Every wire transfer contributes one line and no other row can be displayed.
def rendered(rows: List<&2, M.Transfer>, -lines: List<&2, String>) -> Type:
  match rows:
    case Nil{}:
      {lines == [] : List<&2, String>}
    case Con{M.Transfer{key, amount}, rest}:
      &text: String -> &tail: List<&2, String> ->
        {lines == (text ++ "  " ++ Int.U64.show(M.amount.word(amount)) ++ " lamports") <> tail : List<&2, String>} &
        {text == M.address(key) : String} &
        {Address.decode(text) == Some{key} : Maybe<&2, List<&2, Nat>>} &
        rendered(rest, tail)

def prepared(-wire: List<&2, Nat>, -payer: List<&2, Nat>, result: Result<&2, &2, String, M.Request>) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{M.Request{preimage, signer, lines}}:
      &rows: List<&2, M.Transfer> ->
      {wire == preimage : List<&2, Nat>} &
      {signer == M.address(payer) : String} &
      {Address.decode(signer) == Some{payer} : Maybe<&2, List<&2, Nat>>} &
      rendered(rows, lines) & message(preimage, payer, rows)
