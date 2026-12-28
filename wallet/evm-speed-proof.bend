import Base
import ./evm-speed.bend as S
import ./change.bend as C
import ./change-proof.bend as Change
import ../evm/grant.bend as G
import ./evm-budget.bend as B
import ./evm-budget-proof.bend as P
import ../evm/intent.bend as I
import ../evm/token.bend as T
import ../evm/swap.bend as X
import ../evm/vault.bend as V
import ./vault-plan.bend as Plan
import ../evm/encode.bend as Encode
import ../evm/wire.bend as Wire
import bend-mathlib@0.8.0.0/nat.bend as N

def same(p: S.Payment, result: S.Payment, tip: I.Octets, price: I.Octets, +bytes: I.Octets) -> Type:
  match p:
    case S.Vault{s, pins, V.Terms{n, _, _, g, r, x}}:
      {result == S.Vault{s, pins, V.Terms{n, tip, price, g, r, x}} : S.Payment}
    case S.Swap{s, owner, X.Terms{n, _, _, g, a, b, f, d, x, y}}:
      {result == S.Swap{s, owner, X.Terms{n, tip, price, g, a, b, f, d, x, y}} : S.Payment}
    case S.Native{s, I.Transfer{chain, nonce, _, _, gas, to, value}}:
      {result == S.Native{s, I.Transfer{chain, nonce, tip, price, gas, to, value}} : S.Payment}
    case S.Token{s, T.Payment{net, nonce, _, _, gas, contract, to, units}, False{}}:
      {result == S.Token{s, T.Payment{net, nonce, tip, price, gas, contract, to, units}, False{}} : S.Payment}
    case S.Token{s, T.Payment{+net, nonce, _, _, gas, contract, spender, units}, True{}}:
      +q : T.Payment = T.Payment{net, nonce, tip, price, gas, contract, spender, units}
      {result == S.Token{s, q, True{}} : S.Payment} &
      (({C.encode(q) == Done{bytes} : I.Parse(I.Octets)} ->
        {bytes == G.raw(q) : I.Octets} & {G.prepare(bytes,net) == Done{q} : I.Parse(T.Payment)}) &
       ({G.prepare(G.raw(q),net) == Done{q} : I.Parse(T.Payment)} -> {C.encode(q) == Done{G.raw(q)} : I.Parse(I.Octets)}))

# Re-estimating gas changes the request; bumping 255 to 281 changes the encoded length.
law preserve:
  for +p: S.Payment
  for +tip: I.Octets
  for +price: I.Octets
  for bytes: I.Octets
  same(p, S.reprice(p, tip, price), tip, price, bytes)

def preserve(p, tip, price, bytes):
  match p:
    case S.Vault{_, _, V.Terms{_, _, _, _, _, _}}: {==}
    case S.Swap{_, _, X.Terms{_, _, _, _, _, _, _, _, _, _}}: {==}
    case S.Native{_, I.Transfer{_, _, _, _, _, _, _}}: {==}
    case S.Token{_, T.Payment{_, _, _, _, _, _, _, _}, False{}}: {==}
    case S.Token{_, T.Payment{net, nonce, _, _, gas, contract, spender, units}, True{}}:
      ({==}, Change.signer_roundtrip(T.Payment{net, nonce, tip, price, gas, contract, spender, units}, bytes))

law cancel_fields:
  for +net: I.Network
  for +sender: I.Octets
  for +nonce: I.Octets
  for +tip: I.Octets
  for +price: I.Octets
  for +gas: I.Octets
  {Encode.fields(S.cancel(net, sender, nonce, tip, price, gas)) ==
    List.append(&2, Nat, Wire.scalar(I.chain(net)),
    List.append(&2, Nat, Wire.scalar(nonce),
    List.append(&2, Nat, Wire.scalar(tip),
    List.append(&2, Nat, Wire.scalar(price),
    List.append(&2, Nat, Wire.scalar(gas),
    148n <> List.append(&2, Nat, sender, [128n, 128n, 192n])))))) : I.Octets}

def cancel_fields(net, sender, nonce, tip, price, gas):
  {==}

def padding(+y: Nat, +b: Nat, h: N.le(y, 2550n)) ->
  {Nat.add(Nat.sub(2550n, y), Nat.add(9n, Nat.add(y, Nat.mul(256n, b)))) == Nat.add(255n, Nat.mul(256n, Nat.add(9n, b))) : Nat}:
  +pad = Nat.sub(2550n, y)
  +v = Nat.mul(256n, b)
  %N.add_left_comm(9n, pad, Nat.add(y, v)) : {_ == Nat.add(255n, Nat.mul(256n, Nat.add(9n, b))) : Nat}
  %N.add_assoc(pad, y, v) : {Nat.add(9n, _) == Nat.add(255n, Nat.mul(256n, Nat.add(9n, b))) : Nat}
  %Equal.sym(Nat, Nat.add(pad, y), 2550n, N.sub_add_cancel(2550n, y, h)) : {Nat.add(9n, Nat.add(_, v)) == Nat.add(255n, Nat.mul(256n, Nat.add(9n, b))) : Nat}
  %N.mul_add_sym(256n, 9n, b) : {Nat.add(9n, Nat.add(2550n, v)) == Nat.add(255n, _) : Nat}
  {==}

def column(+x: Nat, +a: Nat, +y: Nat, +b: Nat, h: N.le(y, 2550n)) ->
  {Nat.is_le(Nat.add(Nat.div(Nat.add(Nat.sub(2550n, y), x), 256n), a), Nat.add(9n, b)) ==
   Nat.is_le(Nat.add(x, Nat.mul(256n, a)), Nat.add(9n, Nat.add(y, Nat.mul(256n, b)))) : Bool}:
  +pad = Nat.sub(2550n, y)
  +u = Nat.mul(256n, a)
  +rhs = Nat.add(9n, Nat.add(y, Nat.mul(256n, b)))
  %N.add_mul_div_left(Nat.add(pad, x), a, 255n) : {Nat.is_le(_, Nat.add(9n, b)) == Nat.is_le(Nat.add(x, u), rhs) : Bool}
  %N.add_assoc_sym(pad, x, u) : {Nat.is_le(Nat.div(_, 256n), Nat.add(9n, b)) == Nat.is_le(Nat.add(x, u), rhs) : Bool}
  %N.add_le_add_iff_left_sym(pad, Nat.add(x, u), rhs) : {Nat.is_le(Nat.div(Nat.add(pad, Nat.add(x, u)), 256n), Nat.add(9n, b)) == _ : Bool}
  %Equal.sym(Nat, Nat.add(pad, rhs), Nat.add(255n, Nat.mul(256n, Nat.add(9n, b))), padding(y, b, h)) :
    {Nat.is_le(Nat.div(Nat.add(pad, Nat.add(x, u)), 256n), Nat.add(9n, b)) == Nat.is_le(Nat.add(pad, Nat.add(x, u)), _) : Bool}
  P.quotient(Nat.add(pad, Nat.add(x, u)), 255n, Nat.add(9n, b))

def scaled(+m: Nat, +x: Nat, +a: Nat) ->
  {Nat.mul(m, Nat.add(x, Nat.mul(256n, a))) == Nat.add(Nat.mul(m, x), Nat.mul(256n, Nat.mul(m, a))) : Nat}:
  %N.mul_add_sym(m, x, Nat.mul(256n, a)) : {_ == Nat.add(Nat.mul(m, x), Nat.mul(256n, Nat.mul(m, a))) : Nat}
  %N.mul_left_comm(256n, m, a) : {Nat.add(Nat.mul(m, x), _) == Nat.add(Nat.mul(m, x), Nat.mul(256n, Nat.mul(m, a))) : Nat}
  {==}

def carry(+n: Nat, +old: I.Octets, +new: I.Octets, +c: Nat, h: P.bytes(n, new)) ->
  {S.fits(n, old, new, c) == Nat.is_le(Nat.add(c, Nat.mul(11n, P.number(n, old))), Nat.add(9n, Nat.mul(10n, P.number(n, new)))) : Bool}:
  match n:
    case 0n:
      %N.add_zero_sym(c) : {Nat.is_le(c, 9n) == Nat.is_le(_, 9n) : Bool}
      {==}
    case 1n+k:
      (bounded, tail) = h
      +a = P.number(k, B.rest(old))
      +b = P.number(k, B.rest(new))
      +u = Nat.mul(11n, a)
      +v = Nat.mul(10n, b)
      +d = Nat.mul(11n, B.digit(old))
      +x = Nat.add(c, d)
      +y = Nat.mul(10n, B.digit(new))
      +q = Nat.div(Nat.add(Nat.sub(2550n, y), x), 256n)
      +lhs = Nat.mul(11n, P.number(1n+k, old))
      +rhs = Nat.mul(10n, P.number(1n+k, new))
      %Equal.sym(Bool, S.fits(k, B.rest(old), B.rest(new), q), Nat.is_le(Nat.add(q, u), Nat.add(9n, v)), carry(k, B.rest(old), B.rest(new), q, tail)) :
        {_ == Nat.is_le(Nat.add(c, lhs), Nat.add(9n, rhs)) : Bool}
      %Equal.sym(Nat, lhs, Nat.add(d, Nat.mul(256n, u)), scaled(11n, B.digit(old), a)) :
        {Nat.is_le(Nat.add(q, u), Nat.add(9n, v)) == Nat.is_le(Nat.add(c, _), Nat.add(9n, rhs)) : Bool}
      %N.add_assoc(c, d, Nat.mul(256n, u)) : {Nat.is_le(Nat.add(q, u), Nat.add(9n, v)) == Nat.is_le(_, Nat.add(9n, rhs)) : Bool}
      %Equal.sym(Nat, rhs, Nat.add(y, Nat.mul(256n, v)), scaled(10n, B.digit(new), b)) :
        {Nat.is_le(Nat.add(q, u), Nat.add(9n, v)) == Nat.is_le(Nat.add(x, Nat.mul(256n, u)), Nat.add(9n, _)) : Bool}
      column(x, u, y, v, N.mul_le_mul_left(B.digit(new), 255n, 10n, bounded))

def enough(old: I.Octets, new: I.Octets) -> Bool:
  Nat.is_le(Nat.mul(11n, P.wei(old)), Nat.mul(10n, P.wei(new)))

def raised(+old: I.Octets, +new: I.Octets, h: P.valid(new)) ->
  {S.raised(old, new) == enough(old, new) : Bool}:
  %N.add_le_add_iff_left_sym(9n, Nat.mul(11n, P.wei(old)), Nat.mul(10n, P.wei(new))) : {S.raised(old, new) == _ : Bool}
  carry(32n, List.reverse(&2, Nat, old), List.reverse(&2, Nat, new), 9n, h)

def all(prior: List<&2, S.Fees>, +tip: I.Octets, +price: I.Octets) -> Bool:
  match prior:
    case Nil{}: True{}
    case Con{S.Fees{a, b}, rest}: enough(a, tip) && enough(b, price) && all(rest, tip, price)

def family(+prior: List<&2, S.Fees>, +tip: I.Octets, +price: I.Octets, +ht: P.valid(tip), +hp: P.valid(price)) ->
  {S.increases(prior, tip, price) == all(prior, tip, price) : Bool}:
  match prior:
    case Nil{}: {==}
    case Con{S.Fees{+a, +b}, +rest}:
      pair = P.both(S.raised(a, tip), S.raised(b, price), enough(a, tip), enough(b, price), raised(a, tip, ht), raised(b, price, hp))
      P.both(S.raised(a, tip) && S.raised(b, price), S.increases(rest, tip, price), enough(a, tip) && enough(b, price), all(rest, tip, price), pair, family(rest, tip, price, ht, hp))

def accepted(d: S.Decision) -> Bool:
  match d:
    case S.Accept{}: True{}
    case _: False{}

def decision(+ok: Bool, +within: Bool) ->
  {accepted(S.decide(ok, within)) == (ok && within) : Bool}:
  match ok within:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def order(+tip: I.Octets, +price: I.Octets, ht: P.valid(tip), hp: P.valid(price)) ->
  {(B.covers(0n, [], [1n], tip) && B.covers(0n, [], tip, price)) == (Nat.is_le(P.wei([1n]), P.wei(tip)) && Nat.is_le(P.wei(tip), P.wei(price))) : Bool}:
  P.both(B.covers(0n, [], [1n], tip), B.covers(0n, [], tip, price), Nat.is_le(P.wei([1n]), P.wei(tip)), Nat.is_le(P.wei(tip), P.wei(price)), P.exact_debit(0n, [], [1n], tip, ht), P.exact_debit(0n, [], tip, price, hp))

law exact:
  for +prior: List<&2, S.Fees>
  for +gas: Nat
  for +tip: I.Octets
  for +price: I.Octets
  for +budget: I.Octets
  for +ht: P.valid(tip)
  for +hp: P.valid(price)
  for hb: P.valid(budget)
  {accepted(S.check(prior, gas, tip, price, budget)) ==
   (Nat.is_le(P.wei([1n]), P.wei(tip)) && Nat.is_le(P.wei(tip), P.wei(price)) && all(prior, tip, price) && Nat.is_le(P.debit(gas, P.wei(price), P.wei([])), P.wei(budget))) : Bool}

def exact(prior, gas, tip, price, budget, ht, hp, hb):
  +a = B.covers(0n, [], [1n], tip) && B.covers(0n, [], tip, price)
  +b = Nat.is_le(P.wei([1n]), P.wei(tip)) && Nat.is_le(P.wei(tip), P.wei(price))
  +ok = a && S.increases(prior, tip, price)
  +within = B.covers(gas, price, [], budget)
  +cost = P.debit(gas, P.wei(price), P.wei([]))
  +spec = b && all(prior, tip, price)
  raises = P.both(a, S.increases(prior, tip, price), b, all(prior, tip, price), order(tip, price, ht, hp), family(prior, tip, price, ht, hp))
  %Equal.sym(Bool, accepted(S.decide(ok, within)), ok && within, decision(ok, within)) : {_ == (spec && Nat.is_le(cost, P.wei(budget))) : Bool}
  P.both(ok, within, spec, Nat.is_le(cost, P.wei(budget)), raises, P.gas_bound(gas, price, budget, hb))
