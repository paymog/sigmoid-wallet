import Base
import ./bitcoin/address.bend as Addr
import ./bitcoin/bip32.bend as Bip
import ./bitcoin/tx.bend as Tx
import ./bitcoin/derivation-program.bend as P
import ./derivation-trace.bend as T

def Replay(-A: Type) -> Type:
  T.Replay(P.Request, A)

def master(net: Addr.Network, seed: List<&2, Nat>) -> Replay(Bip.Ext):
  P.master(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.fail(P.Request)), ~(T.ask(P.Request)), net, seed)

def path(ss: List<&2, Bip.Step>, e: Bip.Ext) -> Replay(Bip.Ext):
  P.derive(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.fail(P.Request)), ~(T.ask(P.Request)), ss, e)

def compressed(e: Bip.Ext) -> Replay(P.Signer):
  P.compressed(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.fail(P.Request)), ~(T.ask(P.Request)), e)

def taproot(s: P.Signer) -> Replay(P.Signer):
  P.taproot(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.ask(P.Request)), s)

def master.expected(ok: Bool, +net: Addr.Network, +i: List<&2, Nat>, st: T.State<P.Request>) -> T.Outcome<P.Request, Bip.Ext>:
  match ok:
    case True{}:
      T.Success{Bip.Ext{Bip.prv.version(net), 0n, [0n, 0n, 0n, 0n], 0n, List.drop(&2, Nat, i, 32n), Bip.Private{List.take(&2, Nat, i, 32n)}}, st}
    case False{}:
      T.Failure{"bip32: the seed gives an invalid master key", st}

def master.finish(ok: Bool, +net: Addr.Network, +i: List<&2, Nat>, +st: T.State<P.Request>) ->
  {P.finish(~Replay, ~(T.pure(P.Request)), ~(T.fail(P.Request)), net, i, ok)(st) == master.expected(ok, net, i, st) : T.Outcome<P.Request, Bip.Ext>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

# The HMAC key is ASCII Bitcoin seed; the seed is the whole HMAC message.
def master.transcript(+net: Addr.Network, +seed: List<&2, Nat>, +i: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {master(net, seed)(T.State{Con{i, tail}, qs}) == master.expected(Bip.seckey.ok(List.take(&2, Nat, i, 32n)), net, i,
    T.State{tail, Con{P.Hmac512{[66n, 105n, 116n, 99n, 111n, 105n, 110n, 32n, 115n, 101n, 101n, 100n], seed}, qs}}) : T.Outcome<P.Request, Bip.Ext>}:
  master.finish(Bip.seckey.ok(Bip.left(i)), net, i, T.State{tail, Con{P.Hmac512{Tx.octets("Bitcoin seed"), seed}, qs}})

# The reply to compressed SEC1 generation is bound to the exact private input.
def compressed.transcript(+v: Nat, +d: Nat, +fp: List<&2, Nat>, +i: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>, +pub: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {compressed(Bip.Ext{v, d, fp, i, cc, Bip.Private{key}})(T.State{Con{pub, tail}, qs}) ==
    T.Success{P.Signer{key, pub}, T.State{tail, Con{P.Compressed{key}, qs}}} : T.Outcome<P.Request, P.Signer>}:
  {==}
# The output being checked is the x-only public key of the tweaked signing secret.
def taproot.transcript(+key: List<&2, Nat>, +pk: List<&2, Nat>, +tag: List<&2, Nat>, +hash: List<&2, Nat>, +secret: List<&2, Nat>, +output: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {taproot(P.Signer{key, pk})(T.State{Con{tag, Con{hash, Con{secret, Con{output, tail}}}}, qs}) ==
    T.Success{P.Signer{secret, output}, T.State{tail,
      Con{P.XOnlyPublic{secret}, Con{P.XOnlyTweak{key, hash}, Con{P.Sha256{Tx.cat(tag, Tx.cat(tag, List.drop(&2, Nat, pk, 1n)))}, Con{P.Sha256{[84n, 97n, 112n, 84n, 119n, 101n, 97n, 107n]}, qs}}}}}} : T.Outcome<P.Request, P.Signer>}:
  {==}

type Round is Data:
  Round{step: Bip.Step, pub: List<&2, Nat>, hash: List<&2, Nat>, digest: List<&2, Nat>, child: List<&2, Nat>}

def steps(rs: List<&2, Round>) -> List<&2, Bip.Step>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Round{s, _, _, _, _}, rest}:
      Con{s, steps(rest)}

def replies(rs: List<&2, Round>, tail: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match rs:
    case Nil{}:
      tail
    case Con{Round{_, pub, hash, digest, child}, rest}:
      Con{pub, Con{hash, Con{digest, Con{child, replies(rest, tail)}}}}

def expected.child(+v: Nat, +d: Nat, +idx: Nat, +hash: List<&2, Nat>, +i: List<&2, Nat>, +key: List<&2, Nat>) -> Bip.Ext:
  Bip.Ext{v, 1n+d, List.take(&2, Nat, hash, 4n), idx, List.drop(&2, Nat, i, 32n), Bip.Private{key}}

def ser32(+x: Nat) -> List<&2, Nat>:
  +b = Nat.div(x, 256n)
  +c = Nat.div(b, 256n)
  +d = Nat.div(c, 256n)
  [Nat.mod(d, 256n), Nat.mod(c, 256n), Nat.mod(b, 256n), Nat.mod(x, 256n)]

def expected.message(hard: Bool, key: List<&2, Nat>, pub: List<&2, Nat>, idx: Nat) -> List<&2, Nat>:
  match hard:
    case True{}:
      Con{0n, Tx.cat(key, ser32(idx))}
    case False{}:
      Tx.cat(pub, ser32(idx))

def expected.asks(+hard: Bool, +key: List<&2, Nat>, +pub: List<&2, Nat>, +idx: Nat, +cc: List<&2, Nat>, +i: List<&2, Nat>, +qs: List<&2, P.Request>) -> List<&2, P.Request>:
  Con{P.Tweak{True{}, key, List.take(&2, Nat, i, 32n)},
    Con{P.Hmac512{cc, expected.message(hard, key, pub, idx)}, Con{P.Hash160{pub}, Con{P.Compressed{key}, qs}}}}

def round.good(hard: Bool, +idx: Nat, +v: Nat, +d: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>, +pub: List<&2, Nat>, +hash: List<&2, Nat>, +digest: List<&2, Nat>, +child: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {P.step.key(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.fail(P.Request)), ~(T.ask(P.Request)), v, d, cc, idx, hard, Bip.Private{key})(T.State{Con{pub, Con{hash, Con{digest, Con{child, tail}}}}, qs}) ==
    T.Success{expected.child(v, d, idx, hash, digest, child), T.State{tail, expected.asks(hard, key, pub, idx, cc, digest, qs)}} : T.Outcome<P.Request, Bip.Ext>}:
  match hard:
    case True{}:
      {==}
    case False{}:
      {==}

def index(hard: Bool, +i: Nat) -> Nat:
  match hard:
    case True{}:
      Nat.add(i, 2147483648n)
    case False{}:
      i

def round.expected(ok: Bool, +s: Bip.Step, +v: Nat, +d: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>, +pub: List<&2, Nat>, +hash: List<&2, Nat>, +digest: List<&2, Nat>, +child: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) -> T.Outcome<P.Request, Bip.Ext>:
  match ok s:
    case False{} _:
      T.Failure{"bip32: index must be below 2^31 and depth below 255", T.State{Con{pub, Con{hash, Con{digest, Con{child, tail}}}}, qs}}
    case True{} Bip.Step{+i, +hard}:
      +idx = index(hard, i)
      T.Success{expected.child(v, d, idx, hash, digest, child), T.State{tail, expected.asks(hard, key, pub, idx, cc, digest, qs)}}

def round.program(ok: Bool, s: Bip.Step, +v: Nat, +d: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>) -> Replay(Bip.Ext):
  match s:
    case Bip.Step{+i, +hard}:
      P.step.checked(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.fail(P.Request)), ~(T.ask(P.Request)), ok, v, d, cc, i, hard, Bip.Private{key})

def round.checked(ok: Bool, s: Bip.Step, +v: Nat, +d: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>, +pub: List<&2, Nat>, +hash: List<&2, Nat>, +digest: List<&2, Nat>, +child: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {round.program(ok, s, v, d, cc, key)(T.State{Con{pub, Con{hash, Con{digest, Con{child, tail}}}}, qs}) ==
    round.expected(ok, s, v, d, cc, key, pub, hash, digest, child, tail, qs) : T.Outcome<P.Request, Bip.Ext>}:
  match ok s:
    case False{} Bip.Step{_, _}:
      {==}
    case True{} Bip.Step{+i, True{}}:
      round.good(True{}, Nat.add(i, 2147483648n), v, d, cc, key, pub, hash, digest, child, tail, qs)
    case True{} Bip.Step{+i, False{}}:
      round.good(False{}, i, v, d, cc, key, pub, hash, digest, child, tail, qs)

def out.valid(ok: Bool, rejected: T.State<P.Request>, next: Unit -> T.Outcome<P.Request, Bip.Ext>) -> T.Outcome<P.Request, Bip.Ext>:
  match ok:
    case False{}:
      T.Failure{"bip32: index must be below 2^31 and depth below 255", rejected}
    case True{}:
      next(Unit{})

def path.expected(rs: List<&2, Round>, +v: Nat, +d: Nat, fp: List<&2, Nat>, idx: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) -> T.Outcome<P.Request, Bip.Ext>:
  match rs:
    case Nil{}:
      T.Success{Bip.Ext{v, d, fp, idx, cc, Bip.Private{key}}, T.State{tail, qs}}
    case Con{Round{Bip.Step{+i, +hard}, +pub, +hash, +digest, +child}, +rest}:
      +n = index(hard, i)
      out.valid(Bip.child.valid(i, d), T.State{Con{pub, Con{hash, Con{digest, Con{child, replies(rest, tail)}}}}, qs}, u =>
        path.expected(rest, v, 1n+d, List.take(&2, Nat, hash, 4n), n, List.drop(&2, Nat, digest, 32n), child, tail,
          expected.asks(hard, key, pub, n, cc, digest, qs)))

def path.after(ok: Bool, +rest: List<&2, Round>, +v: Nat, +d: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>, +i: Nat, +hard: Bool, +pub: List<&2, Nat>, +hash: List<&2, Nat>, +digest: List<&2, Nat>, +child: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>,
  ih: Unit -> {
    path(steps(rest), expected.child(v, d, index(hard, i), hash, digest, child))(T.State{replies(rest, tail), expected.asks(hard, key, pub, index(hard, i), cc, digest, qs)}) ==
    path.expected(rest, v, 1n+d, List.take(&2, Nat, hash, 4n), index(hard, i), List.drop(&2, Nat, digest, 32n), child, tail, expected.asks(hard, key, pub, index(hard, i), cc, digest, qs)) : T.Outcome<P.Request, Bip.Ext>}) ->
  {T.resume(P.Request, Bip.Ext, Bip.Ext, round.expected(ok, Bip.Step{i, hard}, v, d, cc, key, pub, hash, digest, child, replies(rest, tail), qs), e => path(steps(rest), e)) ==
    out.valid(ok, T.State{Con{pub, Con{hash, Con{digest, Con{child, replies(rest, tail)}}}}, qs}, u =>
      path.expected(rest, v, 1n+d, List.take(&2, Nat, hash, 4n), index(hard, i), List.drop(&2, Nat, digest, 32n), child, tail, expected.asks(hard, key, pub, index(hard, i), cc, digest, qs))) : T.Outcome<P.Request, Bip.Ext>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      ih(Unit{})

# The private path consumes the crypto replies in path order and no replies after a rejected step.
def path.transcript(rs: List<&2, Round>, +v: Nat, +d: Nat, +fp: List<&2, Nat>, +idx: Nat, +cc: List<&2, Nat>, +key: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {path(steps(rs), Bip.Ext{v, d, fp, idx, cc, Bip.Private{key}})(T.State{replies(rs, tail), qs}) ==
    path.expected(rs, v, d, fp, idx, cc, key, tail, qs) : T.Outcome<P.Request, Bip.Ext>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Round{Bip.Step{+i, +hard}, +pub, +hash, +digest, +child}, +rest}:
      %Equal.sym(T.Outcome<P.Request, Bip.Ext>, round.program(Bip.child.valid(i, d), Bip.Step{i, hard}, v, d, cc, key)(T.State{Con{pub, Con{hash, Con{digest, Con{child, replies(rest, tail)}}}}, qs}),
        round.expected(Bip.child.valid(i, d), Bip.Step{i, hard}, v, d, cc, key, pub, hash, digest, child, replies(rest, tail), qs),
        round.checked(Bip.child.valid(i, d), Bip.Step{i, hard}, v, d, cc, key, pub, hash, digest, child, replies(rest, tail), qs)) : {
          T.resume(P.Request, Bip.Ext, Bip.Ext, _, e => path(steps(rest), e)) ==
          path.expected(Con{Round{Bip.Step{i, hard}, pub, hash, digest, child}, rest}, v, d, fp, idx, cc, key, tail, qs) : T.Outcome<P.Request, Bip.Ext>}
      path.after(Bip.child.valid(i, d), rest, v, d, cc, key, i, hard, pub, hash, digest, child, tail, qs, u =>
        path.transcript(rest, v, 1n+d, List.take(&2, Nat, hash, 4n), index(hard, i), List.drop(&2, Nat, digest, 32n), child, tail, expected.asks(hard, key, pub, index(hard, i), cc, digest, qs)))

def seed.path(+net: Addr.Network, seed: List<&2, Nat>, path: List<&2, Bip.Step>) -> Replay(Bip.Ext):
  P.seed.path(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.fail(P.Request)), ~(T.ask(P.Request)), net, seed, path)

def seed.expected(ok: Bool, net: Addr.Network, +rs: List<&2, Round>, +digest: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) -> T.Outcome<P.Request, Bip.Ext>:
  match ok:
    case False{}:
      T.Failure{"bip32: the seed gives an invalid master key", T.State{replies(rs, tail), qs}}
    case True{}:
      path.expected(rs, Bip.prv.version(net), 0n, [0n, 0n, 0n, 0n], 0n, List.drop(&2, Nat, digest, 32n), List.take(&2, Nat, digest, 32n), tail, qs)

def seed.after(ok: Bool, +net: Addr.Network, +rs: List<&2, Round>, +i: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {T.resume(P.Request, Bip.Ext, Bip.Ext, master.expected(ok, net, i, T.State{replies(rs, tail), qs}), e => path(steps(rs), e)) ==
    seed.expected(ok, net, rs, i, tail, qs) : T.Outcome<P.Request, Bip.Ext>}:
  match ok:
    case False{}:
      {==}
    case True{}:
      path.transcript(rs, Bip.prv.version(net), 0n, [0n, 0n, 0n, 0n], 0n, List.drop(&2, Nat, i, 32n), List.take(&2, Nat, i, 32n), tail, qs)

# Run the whole BIP32 private path from the supplied seed and arbitrary crypto replies.
def seed.transcript(+rs: List<&2, Round>, +net: Addr.Network, +seed: List<&2, Nat>, +i: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {seed.path(net, seed, steps(rs))(T.State{Con{i, replies(rs, tail)}, qs}) ==
    seed.expected(Bip.seckey.ok(List.take(&2, Nat, i, 32n)), net, rs, i, tail,
      Con{P.Hmac512{[66n, 105n, 116n, 99n, 111n, 105n, 110n, 32n, 115n, 101n, 101n, 100n], seed}, qs}) : T.Outcome<P.Request, Bip.Ext>}:
  +st = {T.State{Con{i, replies(rs, tail)}, qs} : T.State<P.Request>}
  +asked = {Con{P.Hmac512{Tx.octets("Bitcoin seed"), seed}, qs} : List<&2, P.Request>}
  +ok = Bip.seckey.ok(List.take(&2, Nat, i, 32n))
  %Equal.sym(T.Outcome<P.Request, Bip.Ext>, master(net, seed)(st), master.expected(ok, net, i, T.State{replies(rs, tail), asked}),
    master.transcript(net, seed, i, replies(rs, tail), qs)) : {
      T.resume(P.Request, Bip.Ext, Bip.Ext, _, e => path(steps(rs), e)) ==
      seed.expected(ok, net, rs, i, tail, asked) : T.Outcome<P.Request, Bip.Ext>}
  seed.after(ok, net, rs, i, tail, asked)
