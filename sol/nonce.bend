import Base
import ./message.bend as M
import ../decoding.bend as D

type Account is Data:
  Account{authority: D.Octets, value: D.Octets, fee_le: D.Octets}

def Span() -> Data:
  Result<&2, &2, String, M.Span>

def value(a: D.Octets, result: Span) -> Maybe<&2, Account>:
  match result:
    case Done{M.Span{v, +f}}:
      Bool.pick(Maybe<&2, Account>, Nat.is_eq(List.length(&2, Nat, f), 8n), Some{Account{a, v, f}}, None{})
    case Fail{_}: None{}

def authority(result: Span) -> Maybe<&2, Account>:
  match result:
    case Done{M.Span{a, tail}}: value(a, M.window(32n, tail))
    case Fail{_}: None{}

def header() -> D.Octets:
  [1n,0n,0n,0n,1n,0n,0n,0n]

def body(ok: Bool, tail: D.Octets) -> Maybe<&2, Account>:
  match ok:
    case True{}: authority(M.window(32n, tail))
    case False{}: None{}

def version(result: Span) -> Maybe<&2, Account>:
  match result:
    case Done{M.Span{h, tail}}: body(M.same(h, header()), tail)
    case Fail{_}: None{}

def decode(xs: D.Octets) -> Maybe<&2, Account>:
  version(M.window(8n, xs))

def authorized(owner: String, payer: String, authority: String) -> Bool:
  String.eq(owner, "11111111111111111111111111111111") && String.eq(payer, authority)
