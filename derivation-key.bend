import Base
import ./bitcoin/bip32.bend as Bip
import ./bitcoin/tx.bend as Tx
import ./bitcoin/derivation-program.bend as Derive
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

def slip.master(~M: @-A: Type -> Type, ~ask: Derive.Request -> M(List<&2, Nat>), seed: List<&2, Nat>) -> M(List<&2, Nat>):
  ask(Derive.Hmac512{Tx.octets("ed25519 seed"), seed})

def be32(+i: U32) -> List<&2, Nat>:
  [U32.to_nat(U32.shrn(i, 24n)), U32.to_nat(U32.and(U32.shrn(i, 16n), 255)), U32.to_nat(U32.and(U32.shrn(i, 8n), 255)), U32.to_nat(U32.and(i, 255))]

def slip.step(~M: @-A: Type -> Type, ~ask: Derive.Request -> M(List<&2, Nat>), i: U32, +node: List<&2, Nat>) -> M(List<&2, Nat>):
  ask(Derive.Hmac512{Bip.chain(node), Con{0n, Tx.cat(Bip.left(node), be32(U32.or(i, 2147483648)))}})

def slip.path(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~ask: Derive.Request -> M(List<&2, Nat>), path: List<&2, U32>, root: List<&2, Nat>) -> M(List<&2, Nat>):
  Derive.fold(~M, ~(List<&2, Nat>), ~U32, ~pure, ~bind, ~(i => node => slip.step(~M, ~ask, i, node)), path, root)

def slip.key(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~ask: Derive.Request -> M(List<&2, Nat>), path: List<&2, U32>, seed: List<&2, Nat>) -> M(List<&2, Nat>):
  bind(List<&2, Nat>, List<&2, Nat>, slip.master(~M, ~ask, seed), root =>
    bind(List<&2, Nat>, List<&2, Nat>, slip.path(~M, ~pure, ~bind, ~ask, path, root), node =>
      pure(List<&2, Nat>, Bip.left(node))))

type Request is Data:
  Uncompressed{secret: List<&2, Nat>}
  Keccak{message: List<&2, Nat>}

def sol.signer(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~edpub: List<&2, Nat> -> M(List<&2, Nat>), +secret: List<&2, Nat>) -> M(Derive.Signer):
  bind(List<&2, Nat>, Derive.Signer, edpub(secret), pub => pure(Derive.Signer, Derive.Signer{secret, pub}))

type EvmSigner is Data:
  EvmSigner{secret: List<&2, Nat>, address: String}

def checksum(s: String, hash: String) -> String:
  match s hash:
    case SCon{+c, rest} SCon{Chr{+digit}, more}:
      SCon{Bool.pick(Char, U32.is_ge(digit, 56), Char.to_upper(c), c), checksum(rest, more)}
    case _ _:
      SNil{}

def hex(xs: List<&2, Nat>) -> String:
  Bytes.to_hex(Tx.to_bytes(xs))

def evm.signer(~M: @-A: Type -> Type, ~pure: @-A: Type -> A -> M(A), ~bind: @-A: Type -> @-B: Type -> M(A) -> (A -> M(B)) -> M(B), ~ask: Request -> M(List<&2, Nat>), +secret: List<&2, Nat>) -> M(EvmSigner):
  bind(List<&2, Nat>, EvmSigner, ask(Uncompressed{secret}), point =>
    bind(List<&2, Nat>, EvmSigner, ask(Keccak{List.drop(&2, Nat, point, 1n)}), digest =>
      +lower = hex(List.drop(&2, Nat, digest, 12n))
      bind(List<&2, Nat>, EvmSigner, ask(Keccak{Tx.octets(lower)}), hash =>
        pure(EvmSigner, EvmSigner{secret, "0x" ++ checksum(lower, hex(hash))}))))
