import Base
import ./amount.bend as A
import bend-kit-int@0.2.0.0/int.bend as Int

def scale(+whole: String, +frac: String, point: Bool) -> Maybe<&2, Int.U64>:
  +n = String.length(frac)
  valid = Nat.is_le(n, 8n) && (Bool.not(String.is_empty(whole)) && (String.eq(whole, "0") || Bool.not(String.starts_with(whole, "0"))) &&
    (Bool.not(point) || Nat.is_gt(n, 0n)) && A.digits(whole) && A.digits(frac))
  Bool.pick(Maybe<&2, Int.U64>, valid, Int.U64.read(whole ++ frac ++ String.repeat("0", Nat.sub(8n, n))), None{})

def scaled(parts: List<&2, String>) -> Maybe<&2, Int.U64>:
  match parts:
    case [w]:
      scale(w, "", False{})
    case [w, f]:
      scale(w, f, True{})
    case _:
      None{}

def gate(+ok: Bool, +s: String) ->
  {Bool.pick(Unit -> Maybe<&2, Int.U64>, ok, _ => Int.U64.read(s), _ => None{})(Unit{}) == Bool.pick(Maybe<&2, Int.U64>, ok, Int.U64.read(s), None{}) : Maybe<&2, Int.U64>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def padding(+w: String, +f: String, +point: Bool) -> {A.amount_parts(w, f, point) == scale(w, f, point) : Maybe<&2, Int.U64>}:
  +n = String.length(f)
  gate(Nat.is_le(n, 8n) && (Bool.not(String.is_empty(w)) && (String.eq(w, "0") || Bool.not(String.starts_with(w, "0"))) &&
    (Bool.not(point) || Nat.is_gt(n, 0n)) && A.digits(w) && A.digits(f)), w ++ f ++ String.repeat("0", Nat.sub(8n, n)))

def decimal(+xs: List<&2, String>) -> {A.parts(xs) == scaled(xs) : Maybe<&2, Int.U64>}:
  match xs:
    case []:
      {==}
    case [w]:
      padding(w, "", False{})
    case [w, f]:
      padding(w, f, True{})
    case _ <> _ <> _ <> _:
      {==}

def policy(amount: Maybe<&2, Int.U64>, total: Maybe<&2, Int.U64>, held: Maybe<&2, Int.U64>) -> Bool:
  match amount total held:
    case Some{+a} Some{+t} Some{+h}:
      Int.U64.is_le(h, t) && (Bool.not(Int.U64.is_zero(a)) && Int.U64.is_le(a, Int.U64.sub(t, h)))
    case _ _ _:
      False{}

def reserve(+ok: Bool, +a: Int.U64, +balance: Int.U64) ->
  {A.admits(Some{a}, Bool.pick(Maybe<&2, Int.U64>, ok, Some{balance}, None{})) == (ok && (Bool.not(Int.U64.is_zero(a)) && Int.U64.is_le(a, balance))) : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      {==}

def held(+amount: Maybe<&2, Int.U64>, +total: Maybe<&2, Int.U64>, +hold: Maybe<&2, Int.U64>) ->
  {A.admits(amount, A.spendable(total, hold)) == policy(amount, total, hold) : Bool}:
  match amount total hold:
    case None{} _ _:
      {==}
    case Some{_} None{} _:
      {==}
    case Some{_} Some{_} None{}:
      {==}
    case Some{a} Some{+t} Some{+h}:
      reserve(Int.U64.is_le(h, t), a, Int.U64.sub(t, h))

law spot_budget:
  for +amount: String
  for +total: String
  for +hold: String
  {A.admits(A.decode(amount), A.spendable(A.decode(total), A.decode(hold))) ==
   policy(scaled(String.split(amount, '.')), scaled(String.split(total, '.')), scaled(String.split(hold, '.'))) : Bool}

def spot_budget(amount, total, hold):
  +a = String.split(amount, '.')
  +t = String.split(total, '.')
  +h = String.split(hold, '.')
  %decimal(a) : {A.admits(A.parts(a), A.spendable(A.parts(t), A.parts(h))) == policy(_, scaled(t), scaled(h)) : Bool}
  %decimal(t) : {A.admits(A.parts(a), A.spendable(A.parts(t), A.parts(h))) == policy(A.parts(a), _, scaled(h)) : Bool}
  %decimal(h) : {A.admits(A.parts(a), A.spendable(A.parts(t), A.parts(h))) == policy(A.parts(a), A.parts(t), _) : Bool}
  held(A.parts(a), A.parts(t), A.parts(h))
