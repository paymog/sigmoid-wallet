import Base
import ../input.bend as Input
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../bitcoin/address.bend as Addr
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp

type Choice is Data:
  Skip{}
  Refuse{}
  Owned{tap: Bool, pub: List<&2, Nat>, path: List<&2, Bip.Step>}

def path(+tap: Bool, xs: List<&2, Nat>) -> Maybe<&2, List<&2, Bip.Step>>:
  match xs:
    case Con{+purpose, Con{+coin, Con{+account, Con{+branch, Con{+idx, Nil{}}}}}}:
      +hard = U32.to_nat(2147483648)
      +want = Bool.pick(Nat, tap, 86n, 84n)
      +ok = Nat.is_eq(purpose, Nat.add(hard, want)) && Nat.is_eq(coin, 2147483649n) && Nat.is_le(hard, account) && Nat.is_le(branch, 1n) && Nat.is_lt(idx, hard)
      Bool.pick(Maybe<&2, List<&2, Bip.Step>>, ok, Some{[Bip.Step{want, True{}}, Bip.Step{1n, True{}}, Bip.Step{Nat.sub(account, hard), True{}}, Bip.Step{branch, False{}}, Bip.Step{idx, False{}}]}, None{})
    case _:
      None{}

def choose(+tap: Bool, +pub: List<&2, Nat>, choice: Choice, steps: Maybe<&2, List<&2, Bip.Step>>) -> Choice:
  match choice steps:
    case Skip{} Some{+steps}:
      Owned{tap, pub, steps}
    case _ _:
      Refuse{}

def segwit.keys(ds: List<&2, P.Derivation>, +fp: List<&2, Nat>, +choice: Choice) -> Choice:
  match ds:
    case Nil{}:
      choice
    case Con{P.Derivation{+pub, P.Origin{+f, +indices}}, rest}:
      +next = Bool.pick(Choice, P.same(f, fp), choose(False{}, pub, choice, path(False{}, indices)), choice)
      segwit.keys(rest, fp, next)

def tap.choice(ours: Bool, leaves: List<&2, List<&2, Nat>>, +pub: List<&2, Nat>, +indices: List<&2, Nat>, choice: Choice) -> Choice:
  match ours leaves:
    case True{} Nil{}:
      choose(True{}, pub, choice, path(True{}, indices))
    case True{} _:
      Refuse{}
    case False{} _:
      choice

def tap.keys(ds: List<&2, P.TapDerivation>, +fp: List<&2, Nat>, choice: Choice) -> Choice:
  match ds:
    case Nil{}:
      choice
    case Con{P.TapDerivation{+pub, +leaves, P.Origin{+f, +indices}}, rest}:
      tap.keys(rest, fp, tap.choice(P.same(f, fp), leaves, pub, indices, choice))

def sighash(+tap: Bool, t0: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match t0:
    case None{}:
      Some{Bool.pick(Nat, tap, 0n, 1n)}
    case Some{+t}:
      Bool.pick(Maybe<&2, Nat>, Nat.is_eq(t, 1n) || (tap && Nat.is_eq(t, 0n)), Some{t}, None{})

type Job is Type:
  Keep{entries: List<&2, P.Entry>}
  Wpkh{entries: List<&2, P.Entry>, pub: List<&2, Nat>, key: Bytes.Bytes, digest: U32 & Array<U32>}
  Tap{entries: List<&2, P.Entry>, sighash: Nat, key: Bytes.Bytes, digest: U32 & Array<U32>}

def signed.field(m: List<&2, P.Entry>) -> Bool:
  match m:
    case Nil{}:
      False{}
    case Con{P.Entry{Con{+ty, _}, _}, rest}:
      Nat.is_eq(ty, 2n) || Nat.is_eq(ty, 7n) || Nat.is_eq(ty, 8n) || Nat.is_eq(ty, 19n) || Nat.is_eq(ty, 20n) || signed.field(rest)
    case Con{_, rest}:
      signed.field(rest)

def script.field(m: List<&2, P.Entry>) -> Bool:
  match m:
    case Nil{}:
      False{}
    case Con{P.Entry{Con{+ty, _}, _}, rest}:
      Nat.is_eq(ty, 4n) || Nat.is_eq(ty, 5n) || Nat.is_eq(ty, 21n) || Nat.is_eq(ty, 24n) || script.field(rest)
    case Con{_, rest}:
      script.field(rest)

def internal.ok(pub: List<&2, Nat>, key: Maybe<&2, List<&2, Nat>>) -> Bool:
  match key:
    case None{}:
      True{}
    case Some{internal}:
      P.same(pub, internal)

def wpkh.prepare(s: Addr.Script, prev: Tx.TxOut, tx: Tx.Tx, i: Nat, key: Bytes.Bytes, pub: List<&2, Nat>, m: List<&2, P.Entry>) -> IO(Job):
  match s:
    case Addr.P2WPKH{+h}:
      Tx.TxOut{value, script} = prev
      do IO<Job>:
        Input.check(P.same(script, Addr.script(Addr.P2WPKH{h})), "Wrong SegWit input script")
        digest : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Btc.sighash.bip143(tx, i, Addr.script(Addr.P2PKH{h}), value, 1n))
        return Wpkh{m, pub, key, digest}
    case _:
      IO.die(Job, 1, "Expected a P2WPKH script")

def prepare.key(tap: Bool, +key: List<&2, Nat>, +pub: List<&2, Nat>, +derived: List<&2, Nat>, +tx: Tx.Tx, +i: Nat, prevs: List<&2, Tx.TxOut>, prev: Tx.TxOut, +m: List<&2, P.Entry>, +t: Nat) -> IO(Job):
  match tap prev:
    case False{} Tx.TxOut{value, script_bytes}:
      do IO<Job>:
        Input.check(P.same(pub, derived), "Wrong SegWit derivation key")
        script : Addr.Script <- IO.try(Addr.Script, Btc.p2wpkh.script(derived))
        wpkh.prepare(script, Tx.TxOut{value, script_bytes}, tx, i, Tx.to_bytes(key), derived, m)
    case True{} Tx.TxOut{_, script_bytes}:
      +x = List.drop(&2, Nat, derived, 1n)
      do IO<Job>:
        Input.check(P.same(pub, x) && internal.ok(x, P.in.tap_internal_key(m)), "Wrong Taproot derivation key")
        expected : Addr.Script <- IO.try(Addr.Script, Btc.p2tr.script(x, None{}))
        Input.check(P.same(script_bytes, Addr.script(expected)), "Wrong Taproot input script")
        digest : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Btc.sighash.bip341(tx, i, prevs, t, None{}))
        tweaked : List<&2, Nat> <- IO.try(List<&2, Nat>, Btc.taproot.seckey(key, None{}))
        return Tap{m, t, Tx.to_bytes(tweaked), digest}

def prepare.child(child: Bip.Ext, tap: Bool, pub: List<&2, Nat>, tx: Tx.Tx, i: Nat, prevs: List<&2, Tx.TxOut>, prev: Tx.TxOut, m: List<&2, P.Entry>, t: Nat) -> IO(Job):
  match child:
    case Bip.Ext{_, _, _, _, _, Bip.Private{+key}}:
      do IO<Job>:
        derived : List<&2, Nat> <- IO.try(List<&2, Nat>, Btc.pubkey(key))
        prepare.key(tap, key, pub, derived, tx, i, prevs, prev, m, t)
    case _:
      IO.die(Job, 1, "Expected a private key")

def owned(choice: Choice) -> Bool:
  match choice:
    case Owned{_, _, _}:
      True{}
    case _:
      False{}

def prepare.input(choice: Choice, root: Bip.Ext, tx: Tx.Tx, i: Nat, prevs: List<&2, Tx.TxOut>, prev: Tx.TxOut, +m: List<&2, P.Entry>) -> IO(Job):
  match choice:
    case Skip{}:
      IO.pure(Job, Keep{m})
    case Refuse{}:
      IO.die(Job, 1, "Ambiguous or unsupported input derivation")
    case Owned{+tap, pub, steps}:
      do IO<Job>:
        Input.check(Bool.not(signed.field(m)), "Owned input is already signed or finalized")
        Input.check(Bool.not(script.field(m)), "Unsupported script metadata on owned input")
        t : Nat <- Input.require(Nat, sighash(tap, P.in.sighash_type(m)), "Unsupported sighash on owned input")
        child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(steps, root))
        prepare.child(child, tap, pub, tx, i, prevs, prev, m, t)

def prepare.inputs(ins: List<&2, List<&2, P.Entry>>, ps: List<&2, Tx.TxOut>, +root: Bip.Ext, +fp: List<&2, Nat>, +tx: Tx.Tx, +prevs: List<&2, Tx.TxOut>, +i: Nat, seen: Bool) -> IO(List<Job>):
  match ins ps:
    case Nil{} Nil{}:
      do IO<List<Job>>:
        Input.check(seen, "No matching input")
        return []
    case Con{+m, rest} Con{prev, ps_rest}:
      +choice = tap.keys(P.in.tap_bip32_derivations(m), fp, segwit.keys(P.in.bip32_derivations(m), fp, Skip{}))
      do IO<List<Job>>:
        job : Job <- prepare.input(choice, root, tx, i, prevs, prev, m)
        tail : List<Job> <- prepare.inputs(rest, ps_rest, root, fp, tx, prevs, 1n+i, Bool.or(seen, owned(choice)))
        return job <> tail
    case _ _:
      IO.die(List<Job>, 1, "Wrong input count")

def prepare(root: Bip.Ext, fp: List<&2, Nat>, p: P.Psbt, tx: Tx.Tx, +prevs: List<&2, Tx.TxOut>) -> IO(List<Job>):
  P.Psbt{_, ins, _} = p
  prepare.inputs(ins, prevs, root, fp, tx, prevs, 0n, False{})

def tap.signature(t: Nat, sig: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case 0n:
      sig
    case _:
      Tx.cat(sig, [1n])

def der(r: U32 & Array<U32>) -> IO(U32 & Array<U32>):
  (n, a) = r
  IO.try(U32 & Array<U32>, Secp.ecdsa.der.words(n, a))

def octets(r: U32 & Array<U32>) -> List<&2, Nat>:
  (n, a) = r
  Tx.of_bytes(Bytes.Bytes{n, a})

def schnorr(kn: U32, ka: Array<U32>, hn: U32, ha: Array<U32>, aux: Bytes.Bytes) -> IO(U32 & Array<U32>):
  Bytes.Bytes{an, aa} = aux
  IO.try(U32 & Array<U32>, Secp.schnorr.sign.words(kn, ka, hn, ha, an, aa))

def sign.job(job: Job) -> IO(List<&2, P.Entry>):
  match job:
    case Keep{m}:
      IO.pure(List<&2, P.Entry>, m)
    case Wpkh{m, pub, Bytes.Bytes{kn, ka}, (hn, ha)}:
      do IO<List<&2, P.Entry>>:
        signed : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Secp.ecdsa.sign.words(kn, ka, hn, ha))
        encoded : U32 & Array<U32> <- der(signed)
        return P.in.add_partial_sig(m, pub, Tx.cat(octets(encoded), [1n]))
    case Tap{m, t, Bytes.Bytes{kn, ka}, (hn, ha)}:
      do IO<List<&2, P.Entry>>:
        signed : U32 & Array<U32> <- schnorr(kn, ka, hn, ha, Tx.to_bytes(Addr.zeros(32n)))
        return P.in.add_tap_key_sig(m, tap.signature(t, octets(signed)))

def sign.inputs(jobs: List<Job>) -> IO(List<&2, List<&2, P.Entry>>):
  match jobs:
    case Nil{}:
      IO.pure(List<&2, List<&2, P.Entry>>, [])
    case Con{job, rest}:
      do IO<List<&2, List<&2, P.Entry>>>:
        m : List<&2, P.Entry> <- sign.job(job)
        tail : List<&2, List<&2, P.Entry>> <- sign.inputs(rest)
        return m <> tail

def send(p: P.Psbt, jobs: List<Job>) -> IO(Unit):
  P.Psbt{global, _, outs} = p
  do IO<Unit>:
    signed : List<&2, List<&2, P.Entry>> <- sign.inputs(jobs)
    IO.print(P.serialize.base64(P.Psbt{global, signed, outs}))
