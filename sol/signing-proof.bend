import Base
import ./message.bend as M
import ./token.bend as T
import ./token-proof.bend as Token
import ./build.bend as B
import ./address.bend as Address
import ./request-proof.bend as R
import ./request-spec.bend as S
import ./wire.bend as W
import ./LAWS.bend as L
import ./PROOF.bend as Proof
import bend-mathlib@0.8.0.0/string.bend as Str

def ResultOf() -> Data:
  Result<&2, &2, String, M.Request>

def handoff(+msg: B.Bytes, +signer: String, +lines: List<&2, String>, hash: String) -> Maybe<&2, M.Request>:
  M.bind_hash(Maybe<&2, M.Request>, M.Request{msg, signer, lines}, hash, _ => None{}, m => p => ls => Some{M.Request{m, p, ls}})

def outcome(+ok: Bool, +q: M.Request, +a: String, +b: String, h: {String.eq(a, b) == ok : Bool}) ->
  {Bool.pick(Unit -> Maybe<&2, M.Request>, ok, _ => Some{q}, _ => None{})(Unit{}) == Bool.pick(Maybe<&2, M.Request>, ok, Some{q}, None{}) : Maybe<&2, M.Request>} &
  ({ok == True{} : Bool} -> {a == b : String}):
  match ok:
    case True{}:
      ({==}, _ => Str.eq_of_eq_true(a, b, h))
    case False{}:
      ({==}, yes => Str.eq_of_eq_true(a, b, Equal.trans(Bool, String.eq(a, b), False{}, True{}, h, yes)))

law exact_handoff:
  for +msg: B.Bytes
  for +signer: String
  for +lines: List<&2, String>
  for +hash: String
  {handoff(msg, signer, lines, hash) == Bool.pick(Maybe<&2, M.Request>, String.eq(M.recent_hash(msg), hash), Some{M.Request{msg, signer, lines}}, None{}) : Maybe<&2, M.Request>} &
  ({String.eq(M.recent_hash(msg), hash) == True{} : Bool} -> {M.recent_hash(msg) == hash : String})

def exact_handoff(msg, signer, lines, hash):
  outcome(String.eq(M.recent_hash(msg), hash), M.Request{msg, signer, lines}, M.recent_hash(msg), hash, {==})

law native_success:
  for +msg: B.Bytes
  for +payer: B.Bytes
  for +rows: List<&2, M.Transfer>
  for +name: String
  for +lines: List<&2, String>
  for parsed: {M.parse(msg, payer) == Done{rows} : Result<&2, &2, String, List<&2, M.Transfer>>}
  for rendered: {Address.render(payer) == Some{name} : Maybe<&2, String>}
  for shown: {M.lines(rows) == Some{lines} : Maybe<&2, List<&2, String>>}
  {M.prepare(msg, payer) == Done{M.Request{msg, name, lines}} : ResultOf} & S.prepared(msg, payer, M.prepare(msg, payer))

def native_success(msg, payer, rows, name, lines, parsed, rendered, shown):
  +q : M.Request = M.Request{msg, name, lines}
  (%Equal.sym(Result<&2, &2, String, List<&2, M.Transfer>>, M.parse(msg, payer), Done{rows}, parsed) :
     {Result.bind(&2, &2, String, List<&2, M.Transfer>, M.Request, _, xs => M.request(msg, payer, xs)) == Done{q} : ResultOf}
   %Equal.sym(Maybe<&2, String>, Address.render(payer), Some{name}, rendered) : {M.request.signer(msg, _, rows) == Done{q} : ResultOf}
   %Equal.sym(Maybe<&2, List<&2, String>>, M.lines(rows), Some{lines}, shown) : {M.request.lines(msg, name, _) == Done{q} : ResultOf}
   {==}, R.prepare.exact(msg, payer))

def payer(t: T.Transfer) -> String:
  T.Checked{key, _, _, _, _, _, _, _} = t
  M.address(key)

def accepted(+msg: B.Bytes, +t: T.Transfer, +sig: B.Bytes, r: Maybe<&2, M.Request>) -> Type:
  match r:
    case None{}:
      {T.valid(msg, t) == False{} : Bool}
    case Some{M.Request{+image, signer, lines}}:
      {image == msg : B.Bytes} & {signer == payer(t) : String} & {lines == T.lines(t) : List<&2, String>} &
      Token.agreement(msg, t) & L.inserted(sig, image, W.insert(sig, image))

def checked(+ok: Bool, +msg: B.Bytes, +t: T.Transfer, +sig: B.Bytes, size: {List.length(&2, Nat, sig) == 64n : Nat}, h: {T.valid(msg, t) == ok : Bool}) ->
  accepted(msg, t, sig, Bool.pick(Unit -> Maybe<&2, M.Request>, ok, _ => Some{M.Request{msg, payer(t), T.lines(t)}}, _ => None{})(Unit{})):
  match ok:
    case False{}:
      h
    case True{}:
      ({==}, ({==}, ({==}, (Token.checked_transfer(msg, t, h), Proof.insert.exact(sig, msg, size)))))

law both_messages:
  for +raw: B.Bytes
  for +key: B.Bytes
  for +msg: B.Bytes
  for +t: T.Transfer
  for +sig: B.Bytes
  for +size: {List.length(&2, Nat, sig) == 64n : Nat}
  L.review.and.sign(raw, key, sig, W.unsigned(raw)) & accepted(msg, t, sig, T.request(msg, t))

def both_messages(raw, key, msg, t, sig, size):
  T.Checked{_, _, _, _, _, _, _, _} = t
  (L.reviewed_signature_replacement(raw, key, sig, size), checked(T.valid(msg, t), msg, t, sig, size, {==}))

law spl_success:
  for +t: T.Transfer
  {T.request(T.message(t), t) == Some{M.Request{T.message(t), payer(t), T.lines(t)}} : Maybe<&2, M.Request>}

def spl_success(t):
  T.Checked{_, _, _, _, _, _, _, _} = t
  +msg = T.message(t)
  +q : M.Request = M.Request{msg, payer(t), T.lines(t)}
  %Equal.sym(Bool, T.valid(msg, t), True{}, Token.accepts_checked(t)) :
    {Bool.pick(Unit -> Maybe<&2, M.Request>, _, u => Some{q}, u => None{})(Unit{}) == Some{q} : Maybe<&2, M.Request>}
  {==}
