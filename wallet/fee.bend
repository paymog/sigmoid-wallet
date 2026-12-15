import Base

def round(rate: Nat, extra: Nat) -> Nat:
  +k = extra
  Nat.div(Nat.add(rate, k), 1n+k)

def sat_vb(sat_kvb: Nat) -> Nat:
  round(sat_kvb, 999n)

def checked(m: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match m:
    case None{}:
      None{}
    case Some{+n}:
      Bool.pick(Maybe<&2, Nat>, Nat.is_le(n, 4294967295n), Some{n}, None{})

def decimal(ok: Bool, +whole: String, fraction: String) -> Maybe<&2, Nat>:
  match ok:
    case False{}:
      None{}
    case True{}:
      checked(Nat.read(whole ++ String.take(fraction ++ "00000000", 8n)))

def parts(xs: List<&2, String>) -> Maybe<&2, Nat>:
  match xs:
    case [+whole]:
      decimal(Nat.is_le(String.length(whole), 2n), whole, "")
    case [+whole, +fraction]:
      +n = String.length(fraction)
      decimal(Nat.is_le(String.length(whole), 2n) && Nat.is_lt(0n, n) && Nat.is_le(n, 8n), whole, fraction)
    case _:
      None{}

def sat_kvb(text: String) -> Maybe<&2, Nat>:
  parts(String.split(text, '.'))
