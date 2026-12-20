import Base
import ./spend.bend as S
import ./policy.bend as P
import ./intent.bend as I
import ./balance-proof.bend as B
import ./PROOF.bend as Proof
import ../bitcoin/tx.bend as Tx
import ../bitcoin/address.bend as Addr
import ../amount-word-proof.bend as A
import ../spend/facts.bend as F
import bend-kit-int@0.2.0.0/int.bend as Int
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Payments() -> Data: S.Payments

def scale_zero(n: Nat) -> {A.scale(n, 0n) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +p:
      %Equal.sym(Nat, A.scale(p, 0n), 0n, scale_zero(p)) : {Nat.double(_) == 0n : Nat}
      {==}

def widen(+a: Int.U64) -> {Word.to_nat(256n, P.units(a)) == Int.U64.to_nat(a) : Nat}:
  match a:
    case Int.U64{+w}:
      +z = Word.zero(192n)
      +v = Word.to_nat(64n, w)
      %N.add_zero(v) : {Word.to_nat(256n, P.units(Int.U64{w})) == _ : Nat}
      %scale_zero(64n) : {Word.to_nat(256n, P.units(Int.U64{w})) == Nat.add(v, _) : Nat}
      %L.word_zero_nat(192n) : {Word.to_nat(256n, P.units(Int.U64{w})) == Nat.add(v, A.scale(64n, _)) : Nat}
      A.join.scaled(64n, 192n, w, z)

def paid(xs: Payments) -> Nat:
  match xs:
    case Nil{}: 0n
    case F.Payment{_, w} <> rest: Nat.add(Word.to_nat(256n, w), paid(rest))

def step(+a: Int.U64, +p: Nat, +c: Nat, +s: Nat, h: {Nat.add(p, c) == s : Nat}) ->
  {Nat.add(Nat.add(Word.to_nat(256n, P.units(a)), p), c) == Nat.add(Int.U64.to_nat(a), s) : Nat}:
  %widen(a) : {Nat.add(Nat.add(Word.to_nat(256n, P.units(a)), p), c) == Nat.add(_, s) : Nat}
  %h : {Nat.add(Nat.add(Word.to_nat(256n, P.units(a)), p), c) == Nat.add(Word.to_nat(256n, P.units(a)), _) : Nat}
  N.add_assoc(Word.to_nat(256n, P.units(a)), p, c)

def skip(+a: Nat, +p: Nat, +c: Nat, +s: Nat, h: {Nat.add(p, c) == s : Nat}) ->
  {Nat.add(p, Nat.add(a, c)) == Nat.add(a, s) : Nat}:
  %h : {Nat.add(p, Nat.add(a, c)) == Nat.add(a, _) : Nat}
  %N.add_assoc(p, a, c) : {_ == Nat.add(a, Nat.add(p, c)) : Nat}
  %N.add_comm(a, p) : {Nat.add(_, c) == Nat.add(a, Nat.add(p, c)) : Nat}
  N.add_assoc(a, p, c)

def owned(raw: S.Octets, key: S.Derived) -> Type:
  match key:
    case S.External{}: Empty
    case S.Single{claimed, pub, script}: {claimed == pub : S.Octets} & {raw == script : S.Octets}
    case S.Multi{branch, script}: {branch == 1n : Nat} & {raw == script : S.Octets}

def owns(+raw: S.Octets, +key: S.Derived, +h: {S.owns(raw, key) == True{} : Bool}) -> owned(raw, key):
  match key:
    case S.External{}: Proof.impossible(h)
    case S.Single{+c, +p, +s}:
      (Proof.same(c, p, Proof.and.left(Addr.same(c, p), Addr.same(raw, s), h)),
       Proof.same(raw, s, Proof.and.right(Addr.same(c, p), Addr.same(raw, s), h)))
    case S.Multi{+b, +s}:
      (N.eq_of_is_eq(b, 1n, Proof.and.left(Nat.is_eq(b, 1n), Addr.same(raw, s), h)),
       Proof.same(raw, s, Proof.and.right(Nat.is_eq(b, 1n), Addr.same(raw, s), h)))

def returned(flag: Bool, v: Tx.Sats, rest: Nat) -> Nat:
  match flag:
    case False{}: rest
    case True{}: Nat.add(B.value(I.amount(v)), rest)

def change(os: B.Outs, keys: S.Keys) -> Nat:
  match os keys:
    case Con{Tx.TxOut{v, raw}, xs} Con{k, ks}: returned(S.owns(raw, k), v, change(xs, ks))
    case _ _: 0n

def row(flag: Bool, v: Tx.Sats, raw: S.Octets, key: S.Derived, id: String, ps: Payments, tail: Payments) -> Type:
  match flag:
    case True{}: owned(raw, key) & {ps == tail : Payments}
    case False{}: {ps == F.Payment{id, P.units(I.amount(v))} <> tail : Payments}

def covers(+net: Addr.Network, +wsh: Bool, os: B.Outs, sums: S.Checksums, keys: S.Keys, ps: Payments) -> Type:
  match os sums keys:
    case Nil{} Nil{} Nil{}: {ps == [] : Payments}
    case Con{Tx.TxOut{+v, +raw}, xs} Con{sum, ss} Con{+k, ks}:
      &id: String -> &tail: Payments -> {S.render(net, wsh, Tx.TxOut{v, raw}, sum) == Some{id} : Maybe<&2, String>} &
        row(S.owns(raw, k), v, raw, k, id, ps, tail) & covers(net, wsh, xs, ss, ks, tail)
    case _ _ _: Empty

def spec(+net: Addr.Network, +wsh: Bool, +os: B.Outs, +sums: S.Checksums, +keys: S.Keys, +ps: Payments) -> Type:
  covers(net, wsh, os, sums, keys, ps) & {Nat.add(paid(ps), change(os, keys)) == B.total(os) : Nat}

def ok(net: Addr.Network, wsh: Bool, os: B.Outs, sums: S.Checksums, keys: S.Keys, result: Maybe<&2, Payments>) -> Type:
  match result:
    case None{}: Unit
    case Some{ps}: spec(net, wsh, os, sums, keys, ps)

def redistribute(+flag: Bool, +v: Tx.Sats, +raw: S.Octets, +k: S.Derived, +id: String, +tail: Payments, +c: Nat, +s: Nat,
    -A: Type, h: {S.owns(raw, k) == flag : Bool}, sum: {Nat.add(paid(tail), c) == s : Nat},
    next: row(flag, v, raw, k, id, S.pay(flag, v, id, tail), tail) ->
    {Nat.add(paid(S.pay(flag, v, id, tail)), returned(flag, v, c)) == Nat.add(B.value(I.amount(v)), s) : Nat} -> A) -> A:
  match flag:
    case True{}: next((owns(raw, k, h), {==}), skip(B.value(I.amount(v)), paid(tail), c, s, sum))
    case False{}: next({==}, step(I.amount(v), paid(tail), c, s, sum))

def cons(+net: Addr.Network, +wsh: Bool, +v: Tx.Sats, +raw: S.Octets, +xs: B.Outs, +sum: S.Octets, +ss: S.Checksums,
    +k: S.Derived, +ks: S.Keys, +m: Maybe<&2, String>, +r: Maybe<&2, Payments>,
    address: {S.render(net, wsh, Tx.TxOut{v, raw}, sum) == m : Maybe<&2, String>}, ih: ok(net, wsh, xs, ss, ks, r)) ->
    ok(net, wsh, Tx.TxOut{v, raw} <> xs, sum <> ss, k <> ks,
      Maybe.bind(&2, String, Payments, m, id => Maybe.bind(&2, Payments, Payments, r, rest => Some{S.pay(S.owns(raw, k), v, id, rest)}))):
  match m r:
    case None{} _: Unit{}
    case Some{_} None{}: Unit{}
    case Some{+id} Some{+tail}:
      (covered, balance) = ih
      redistribute(S.owns(raw, k), v, raw, k, id, tail, change(xs, ks), B.total(xs),
        spec(net, wsh, Tx.TxOut{v, raw} <> xs, sum <> ss, k <> ks, S.pay(S.owns(raw, k), v, id, tail)),
        {==}, balance, head => total => ((id, (tail, (address, (head, covered)))), total))

def ordered(+net: Addr.Network, +wsh: Bool, +os: B.Outs, +sums: S.Checksums, +keys: S.Keys) ->
    ok(net, wsh, os, sums, keys, S.payments(net, wsh, os, sums, keys)):
  match os sums keys:
    case Nil{} Nil{} Nil{}: ({==}, {==})
    case Nil{} Nil{} Con{_, _}: Unit{}
    case Nil{} Con{_, _} _: Unit{}
    case Con{_, _} Nil{} _: Unit{}
    case Con{_, _} Con{_, _} Nil{}: Unit{}
    case Con{Tx.TxOut{+v, +raw}, +xs} Con{+sum, +ss} Con{+k, +ks}:
      cons(net, wsh, v, raw, xs, sum, ss, k, ks, S.render(net, wsh, Tx.TxOut{v, raw}, sum),
        S.payments(net, wsh, xs, ss, ks), {==}, ordered(net, wsh, xs, ss, ks))
