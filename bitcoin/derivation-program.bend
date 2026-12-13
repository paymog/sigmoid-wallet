import Base

import ./bip32.bend as Bip
import ./address.bend as Addr
import ./tx.bend as Tx

type Request is Data:
  Hmac512{key: List<&2, Nat>, message: List<&2, Nat>}
  Compressed{secret: List<&2, Nat>}
  Hash160{data: List<&2, Nat>}
  Tweak{private: Bool, key: List<&2, Nat>, tweak: List<&2, Nat>}
  Sha256{message: List<&2, Nat>}
  XOnlyTweak{secret: List<&2, Nat>, tweak: List<&2, Nat>}
  XOnlyPublic{secret: List<&2, Nat>}

def finish(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~fail: @-A: Type -> String -> M(A), +net: Addr.Network, +digest: List<&2, Nat>, valid: Bool) -> M(Bip.Ext):
  match valid:
    case False{}:
      fail(Bip.Ext, "bip32: the seed gives an invalid master key")
    case True{}:
      pure(Bip.Ext, Bip.Ext{Bip.prv.version(net), 0n, [0n, 0n, 0n, 0n], 0n, Bip.chain(digest), Bip.Private{Bip.left(digest)}})

def master(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), +net: Addr.Network, seed: List<&2, Nat>) -> M(Bip.Ext):
  bind(List<&2, Nat>, Bip.Ext, ask(Hmac512{Tx.octets("Bitcoin seed"), seed}),
    +digest => finish(~M, ~pure, ~fail, net, digest, Bip.seckey.ok(Bip.left(digest))))

def child(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~ask: Request -> M(List<&2, Nat>), +version: Nat, +depth: Nat, +chain: List<&2, Nat>, +index: Nat, +hard: Bool, +private: Bool, +key: List<&2, Nat>, +pub: List<&2, Nat>) -> M(Bip.Ext):
  bind(List<&2, Nat>, Bip.Ext, ask(Hash160{pub}), +fp =>
    bind(List<&2, Nat>, Bip.Ext, ask(Hmac512{chain, Bip.child.message(hard, key, pub, index)}), +digest =>
      bind(List<&2, Nat>, Bip.Ext, ask(Tweak{private, key, Bip.left(digest)}), +child =>
        pure(Bip.Ext, Bip.child(version, depth, index, private, fp, digest, child)))))

def child.public(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), +version: Nat, +depth: Nat, +chain: List<&2, Nat>, +index: Nat, hard: Bool, +pub: List<&2, Nat>) -> M(Bip.Ext):
  match hard:
    case True{}:
      fail(Bip.Ext, "bip32: a public key has no hardened children")
    case False{}:
      child(~M, ~pure, ~bind, ~ask, version, depth, chain, index, False{}, False{}, pub, pub)

def step.key(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), +version: Nat, +depth: Nat, +chain: List<&2, Nat>, +index: Nat, +hard: Bool, key: Bip.Key) -> M(Bip.Ext):
  match key:
    case Bip.Private{+secret}:
      bind(List<&2, Nat>, Bip.Ext, ask(Compressed{secret}), pub =>
        child(~M, ~pure, ~bind, ~ask, version, depth, chain, index, hard, True{}, secret, pub))
    case Bip.Public{+pub}:
      child.public(~M, ~pure, ~bind, ~fail, ~ask, version, depth, chain, index, hard, pub)

def step.checked(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), ok: Bool, +version: Nat, +depth: Nat, +chain: List<&2, Nat>, +i: Nat, +hard: Bool, key: Bip.Key) -> M(Bip.Ext):
  match ok:
    case True{}:
      step.key(~M, ~pure, ~bind, ~fail, ~ask, version, depth, chain, Bip.child.number(hard, i), hard, key)
    case False{}:
      fail(Bip.Ext, "bip32: index must be below 2^31 and depth below 255")

def step(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), s: Bip.Step, e: Bip.Ext) -> M(Bip.Ext):
  match s e:
    case Bip.Step{+i, +hard} Bip.Ext{+version, +depth, _, _, +chain, key}:
      step.checked(~M, ~pure, ~bind, ~fail, ~ask, Bip.child.valid(i, depth), version, depth, chain, i, hard, key)

def fold(~M: @-A: Type -> Type, ~A: Type, ~S: Data, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~step: S -> A -> M(A), path: List<&2, S>, root: A) -> M(A):
  match path:
    case Nil{}:
      pure(A, root)
    case Con{s, rest}:
      bind(A, A, step(s, root), child => fold(~M, ~A, ~S, ~pure, ~bind, ~step, rest, child))

def derive(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), path: List<&2, Bip.Step>, root: Bip.Ext) -> M(Bip.Ext):
  fold(~M, ~Bip.Ext, ~Bip.Step, ~pure, ~bind, ~(s => e => step(~M, ~pure, ~bind, ~fail, ~ask, s, e)), path, root)

def seed.path(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), net: Addr.Network, seed: List<&2, Nat>, path: List<&2, Bip.Step>) -> M(Bip.Ext):
  bind(Bip.Ext, Bip.Ext, master(~M, ~pure, ~bind, ~fail, ~ask, net, seed),
    root => derive(~M, ~pure, ~bind, ~fail, ~ask, path, root))

type Signer is Data:
  Signer{secret: List<&2, Nat>, public: List<&2, Nat>}

def public(s: Signer) -> List<&2, Nat>:
  match s:
    case Signer{_, pub}:
      pub

def compressed(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~fail: @-A: Type -> String -> M(A), ~ask: Request -> M(List<&2, Nat>), e: Bip.Ext) -> M(Signer):
  match e:
    case Bip.Ext{_, _, _, _, _, Bip.Private{+key}}:
      bind(List<&2, Nat>, Signer, ask(Compressed{key}), pub => pure(Signer, Signer{key, pub}))
    case Bip.Ext{_, _, _, _, _, Bip.Public{_}}:
      fail(Signer, "Expected a private key")

def tagged.message(+tag: List<&2, Nat>, message: List<&2, Nat>) -> List<&2, Nat>:
  Tx.cat(tag, Tx.cat(tag, message))

def taproot(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~ask: Request -> M(List<&2, Nat>), s: Signer) -> M(Signer):
  match s:
    case Signer{key, pub}:
      bind(List<&2, Nat>, Signer, ask(Sha256{Tx.octets("TapTweak")}), +tag =>
        bind(List<&2, Nat>, Signer, ask(Sha256{tagged.message(tag, List.drop(&2, Nat, pub, 1n))}), tweak =>
          bind(List<&2, Nat>, Signer, ask(XOnlyTweak{key, tweak}), +secret =>
            bind(List<&2, Nat>, Signer, ask(XOnlyPublic{secret}), output =>
              pure(Signer, Signer{secret, output})))))
