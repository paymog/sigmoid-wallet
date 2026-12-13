import Base
import ./message.bend as M

def span(-n: Nat, -xs: List<&2, Nat>, -part: List<&2, Nat>, -tail: List<&2, Nat>) -> Type:
  {List.length(&2, Nat, part) == n : Nat} & {xs == List.append(&2, Nat, part, tail) : List<&2, Nat>}

def window(-n: Nat, -xs: List<&2, Nat>, r: Result<&2, &2, String, M.Span>) -> Type:
  match r:
    case Fail{_}:
      Unit
    case Done{M.Span{part, tail}}:
      span(n, xs, part, tail)

def window.cons(+h: Nat, +n: Nat, +xs: List<&2, Nat>, +r: Result<&2, &2, String, M.Span>, proof: window(n, xs, r)) -> window(1n+n, h <> xs, M.window.prepend(h, r)):
  match r:
    case Fail{_}:
      Unit{}
    case Done{M.Span{part, tail}}:
      (size, joined) = proof
      (%size : {1n+List.length(&2, Nat, part) == 1n+_ : Nat}; {==}, %joined : {h <> xs == h <> _ : List<&2, Nat>}; {==})

def window.exact(+n: Nat, +xs: List<&2, Nat>) -> window(n, xs, M.window(n, xs)):
  match n xs:
    case 0n _:
      ({==}, {==})
    case 1n+_ Nil{}:
      Unit{}
    case 1n+p Con{h, tail}:
      window.cons(h, p, tail, M.window(p, tail), window.exact(p, tail))

# Keys are distinct 32-octet chunks in on-wire order, with one chunk per account.
def layout(keys: List<&2, List<&2, Nat>>, -n: Nat, -xs: List<&2, Nat>, -rest: List<&2, Nat>, -seen: List<&2, List<&2, Nat>>) -> Type:
  match keys:
    case Nil{}:
      {n == 0n : Nat} & {xs == rest : List<&2, Nat>}
    case Con{key, tail}:
      &p: Nat -> &suffix: List<&2, Nat> -> {n == 1n+p : Nat} &
        span(32n, xs, key, suffix) & {Bool.not(M.contains(seen, key)) == True{} : Bool} &
        layout(tail, p, suffix, rest, key <> seen)

def accounts(-n: Nat, -xs: List<&2, Nat>, -seen: List<&2, List<&2, Nat>>, r: Result<&2, &2, String, M.Accounts>) -> Type:
  match r:
    case Fail{_}:
      Unit
    case Done{M.Accounts{keys, rest}}:
      layout(keys, n, xs, rest, seen)

def accounts.cons(+n: Nat, -xs: List<&2, Nat>, +key: List<&2, Nat>, +mid: List<&2, Nat>, -seen: List<&2, List<&2, Nat>>, +r: Result<&2, &2, String, M.Accounts>, part: span(32n, xs, key, mid), fresh: {Bool.not(M.contains(seen, key)) == True{} : Bool}, proof: accounts(n, mid, key <> seen, r)) -> accounts(1n+n, xs, seen, M.accounts.prepend(key, r)):
  match r:
    case Fail{_}:
      Unit{}
    case Done{M.Accounts{_, _}}:
      (n, (mid, ({==}, (part, (fresh, proof)))))

def accounts.check(+n: Nat, -xs: List<&2, Nat>, +key: List<&2, Nat>, +mid: List<&2, Nat>, -seen: List<&2, List<&2, Nat>>, ok: Bool, +r: Result<&2, &2, String, M.Accounts>, part: span(32n, xs, key, mid), fresh: {Bool.not(M.contains(seen, key)) == ok : Bool}, proof: accounts(n, mid, key <> seen, r)) -> accounts(1n+n, xs, seen, Result.bind(&2, &2, String, Unit, M.Accounts, M.checked(&2, Unit, ok, "Duplicate Solana account", Unit{}), _ => M.accounts.prepend(key, r))):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      accounts.cons(n, xs, key, mid, seen, r, part, fresh, proof)

def accounts.step(+n: Nat, -xs: List<&2, Nat>, +seen: List<&2, List<&2, Nat>>, +w: Result<&2, &2, String, M.Span>, part: window(32n, xs, w), rec: @+key: List<&2, Nat> -> @+mid: List<&2, Nat> -> accounts(n, mid, key <> seen, M.accounts(n, mid, key <> seen))) -> accounts(1n+n, xs, seen, Result.bind(&2, &2, String, M.Span, M.Accounts, w, +x => (do Result<&2, &2, String, M.Accounts>:
  +key : List<&2, Nat> = M.span.prefix(x)
  _: Unit <- M.checked(&2, Unit, Bool.not(M.contains(seen, key)), "Duplicate Solana account", Unit{})
  M.accounts.prepend(key, M.accounts(n, M.span.rest(x), key <> seen))))):
  match w:
    case Fail{_}:
      Unit{}
    case Done{M.Span{key, mid}}:
      accounts.check(n, xs, key, mid, seen, Bool.not(M.contains(seen, key)), M.accounts(n, mid, key <> seen), part, {==}, rec(key, mid))

def accounts.exact(+n: Nat, +xs: List<&2, Nat>, +seen: List<&2, List<&2, Nat>>) -> accounts(n, xs, seen, M.accounts(n, xs, seen)):
  match n:
    case 0n:
      ({==}, {==})
    case 1n+p:
      accounts.step(p, xs, seen, M.window(32n, xs), window.exact(32n, xs), key => mid => accounts.exact(p, mid, key <> seen))
