import Base
import ./bitcoin/bip32.bend as Bip
import ./bitcoin/tx.bend as Tx
import ./bitcoin/derivation-program.bend as P
import ./derivation-key.bend as K
import ./derivation-trace.bend as T

def Replay(-A: Type) -> Type:
  T.Replay(P.Request, A)

def fold(path: List<&2, U32>, node: List<&2, Nat>) -> Replay(List<&2, Nat>):
  K.slip.path(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.ask(P.Request)), path, node)

type Round is Data:
  Round{index: U32, digest: List<&2, Nat>}

def path(rs: List<&2, Round>) -> List<&2, U32>:
  match rs:
    case Nil{}:
      Nil{}
    case Con{Round{i, _}, rest}:
      Con{i, path(rest)}

def replies(rs: List<&2, Round>, tail: List<&2, List<&2, Nat>>) -> List<&2, List<&2, Nat>>:
  match rs:
    case Nil{}:
      tail
    case Con{Round{_, digest}, rest}:
      Con{digest, replies(rest, tail)}

def slip.request(+i: U32, +node: List<&2, Nat>) -> P.Request:
  +n = U32.or(i, 2147483648)
  P.Hmac512{List.drop(&2, Nat, node, 32n),
    Con{0n, Tx.cat(List.take(&2, Nat, node, 32n),
      [U32.to_nat(U32.shrn(n, 24n)), U32.to_nat(U32.and(U32.shrn(n, 16n), 255)), U32.to_nat(U32.and(U32.shrn(n, 8n), 255)), U32.to_nat(U32.and(n, 255))])}}

def slip.expected(rs: List<&2, Round>, +node: List<&2, Nat>, tail: List<&2, List<&2, Nat>>, qs: List<&2, P.Request>) -> T.Outcome<P.Request, List<&2, Nat>>:
  match rs:
    case Nil{}:
      T.Success{node, T.State{tail, qs}}
    case Con{Round{+i, digest}, rest}:
      slip.expected(rest, digest, tail, Con{slip.request(i, node), qs})

# Each round feeds the prior right half as HMAC key and its left half into the message.
def slip.path(rs: List<&2, Round>, +node: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {fold(path(rs), node)(T.State{replies(rs, tail), qs}) == slip.expected(rs, node, tail, qs) : T.Outcome<P.Request, List<&2, Nat>>}:
  match rs:
    case Nil{}:
      {==}
    case Con{Round{+i, +digest}, +rest}:
      slip.path(rest, digest, tail, Con{slip.request(i, node), qs})

def slip.key(path: List<&2, U32>, seed: List<&2, Nat>) -> Replay(List<&2, Nat>):
  K.slip.key(~Replay, ~(T.pure(P.Request)), ~(T.bind(P.Request)), ~(T.ask(P.Request)), path, seed)

def final.key(r: T.Outcome<P.Request, List<&2, Nat>>) -> T.Outcome<P.Request, List<&2, Nat>>:
  match r:
    case T.Success{node, st}:
      T.Success{List.take(&2, Nat, node, 32n), st}
    case T.Failure{why, st}:
      T.Failure{why, st}

def final.resume(r: T.Outcome<P.Request, List<&2, Nat>>) ->
  {T.resume(P.Request, List<&2, Nat>, List<&2, Nat>, r, x => T.pure(P.Request, List<&2, Nat>, Bip.left(x))) == final.key(r) : T.Outcome<P.Request, List<&2, Nat>>}:
  match r:
    case T.Success{_, _}:
      {==}
    case T.Failure{_, _}:
      {==}

def slip.keys(st: T.Outcome<P.Request, List<&2, Nat>>, expected: T.Outcome<P.Request, List<&2, Nat>>,
  eq: {st == expected : T.Outcome<P.Request, List<&2, Nat>>}) ->
  {T.resume(P.Request, List<&2, Nat>, List<&2, Nat>, st, x => T.pure(P.Request, List<&2, Nat>, Bip.left(x))) == final.key(expected) : T.Outcome<P.Request, List<&2, Nat>>}:
  %eq : {T.resume(P.Request, List<&2, Nat>, List<&2, Nat>, st, x => T.pure(P.Request, List<&2, Nat>, Bip.left(x))) == final.key(_) : T.Outcome<P.Request, List<&2, Nat>>}
  final.resume(st)

# The seed enters the ed25519 domain and the signing secret is the last left half.
def slip.transcript(+rs: List<&2, Round>, +seed: List<&2, Nat>, +root: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, P.Request>) ->
  {slip.key(path(rs), seed)(T.State{Con{root, replies(rs, tail)}, qs}) ==
    final.key(slip.expected(rs, root, tail, Con{P.Hmac512{[101n, 100n, 50n, 53n, 53n, 49n, 57n, 32n, 115n, 101n, 101n, 100n], seed}, qs})) : T.Outcome<P.Request, List<&2, Nat>>}:
  +asked = {Con{P.Hmac512{Tx.octets("ed25519 seed"), seed}, qs} : List<&2, P.Request>}
  slip.keys(fold(path(rs), root)(T.State{replies(rs, tail), asked}), slip.expected(rs, root, tail, asked), slip.path(rs, root, tail, asked))

def SolReplay(-A: Type) -> Type:
  T.Replay(List<&2, Nat>, A)

def edpub(secret: List<&2, Nat>) -> SolReplay(List<&2, Nat>):
  T.ask(List<&2, Nat>, secret)

def sol.signer(+secret: List<&2, Nat>, +pub: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, List<&2, Nat>>) ->
  {K.sol.signer(~SolReplay, ~(T.pure(List<&2, Nat>)), ~(T.bind(List<&2, Nat>)), ~edpub, secret)(T.State{Con{pub, tail}, qs}) ==
    T.Success{P.Signer{secret, pub}, T.State{tail, Con{secret, qs}}} : T.Outcome<List<&2, Nat>, P.Signer>}:
  {==}

def EvmReplay(-A: Type) -> Type:
  T.Replay(K.Request, A)

def upper.when(test: Bool, c: Char) -> Char:
  match test:
    case True{}:
      Char.to_upper(c)
    case False{}:
      c

def upper.exact(test: Bool, +c: Char) -> {Bool.pick(Char, test, Char.to_upper(c), c) == upper.when(test, c) : Char}:
  match test:
    case True{}:
      {==}
    case False{}:
      {==}

# A lowercase hexadecimal hash digit is at least eight exactly when its code is at least '8'.
def eip55(text: String, hash: String) -> String:
  match text hash:
    case SCon{digit, more} SCon{Chr{+n}, rest}:
      SCon{upper.when(U32.is_ge(n, 56), digit), eip55(more, rest)}
    case _ _:
      SNil{}

def checksum.exact(+text: String, +hash: String) -> {K.checksum(text, hash) == eip55(text, hash) : String}:
  match text hash:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      {==}
    case SCon{_, _} SNil{}:
      {==}
    case SCon{+c, +more} SCon{Chr{+n}, +rest}:
      %upper.exact(U32.is_ge(n, 56), c) : {K.checksum(SCon{c, more}, SCon{Chr{n}, rest}) == SCon{_, eip55(more, rest)} : String}
      %checksum.exact(more, rest) : {K.checksum(SCon{c, more}, SCon{Chr{n}, rest}) == SCon{Bool.pick(Char, U32.is_ge(n, 56), Char.to_upper(c), c), _} : String}
      {==}

# Hash the uncompressed coordinates, keep 20 low bytes, then hash their lowercase hex for EIP-55.
def evm.signer(+secret: List<&2, Nat>, +point: List<&2, Nat>, +digest: List<&2, Nat>, +hash: List<&2, Nat>, +tail: List<&2, List<&2, Nat>>, +qs: List<&2, K.Request>) ->
  {K.evm.signer(~EvmReplay, ~(T.pure(K.Request)), ~(T.bind(K.Request)), ~(T.ask(K.Request)), secret)(T.State{Con{point, Con{digest, Con{hash, tail}}}, qs}) ==
    T.Success{K.EvmSigner{secret, "0x" ++ eip55(K.hex(List.drop(&2, Nat, digest, 12n)), K.hex(hash))},
      T.State{tail, Con{K.Keccak{Tx.octets(K.hex(List.drop(&2, Nat, digest, 12n)))}, Con{K.Keccak{List.drop(&2, Nat, point, 1n)}, Con{K.Uncompressed{secret}, qs}}}}} : T.Outcome<K.Request, K.EvmSigner>}:
  +lower = K.hex(List.drop(&2, Nat, digest, 12n))
  %checksum.exact(lower, K.hex(hash)) : {
    K.evm.signer(~EvmReplay, ~(T.pure(K.Request)), ~(T.bind(K.Request)), ~(T.ask(K.Request)), secret)(T.State{Con{point, Con{digest, Con{hash, tail}}}, qs}) ==
    T.Success{K.EvmSigner{secret, "0x" ++ _},
      T.State{tail, Con{K.Keccak{Tx.octets(lower)}, Con{K.Keccak{List.drop(&2, Nat, point, 1n)}, Con{K.Uncompressed{secret}, qs}}}}} : T.Outcome<K.Request, K.EvmSigner>}
  {==}
