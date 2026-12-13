import Base
import bend-kit-bitcoin@0.1.8.0/bitcoin.bend as Btc
import bend-kit-bitcoin@0.1.8.0/bip32.bend as Bip
import bend-kit-bitcoin@0.1.8.0/psbt.bend as P
import bend-kit-bitcoin@0.1.8.0/tx.bend as Tx
import bend-kit-bitcoin@0.1.8.0/address.bend as Addr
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

def require(ok: Bool, k: Unit -> IO(Maybe<&2, List<&2, P.Entry>>)) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match ok:
    case True{}:
      k(Unit{})
    case False{}:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})

def ecdsa.entry(r: Result<&1, &1, U32 & String, U32 & Array<U32>>, +pub: List<&2, Nat>, +m: List<&2, P.Entry>) -> Maybe<&2, List<&2, P.Entry>>:
  match r:
    case Done{(+n, a)}:
      Some{P.in.add_partial_sig(m, pub, Tx.cat(Tx.of_bytes(Bytes.Bytes{n, a}), [1n]))}
    case Fail{_}:
      None{}

def ecdsa.der(r: Result<&1, &1, U32 & String, U32 & Array<U32>>) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  match r:
    case Done{(+n, a)}:
      Secp.ecdsa.der.words(n, a)
    case Fail{e}:
      IO.pure(Result<&1, &1, U32 & String, U32 & Array<U32>>, Fail{e})

def ecdsa.sign(h: Result<&1, &1, U32 & String, U32 & Array<U32>>, k: Bytes.Bytes, +pub: List<&2, Nat>, +m: List<&2, P.Entry>) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match h:
    case Done{(+hn, ha)}:
      Bytes.Bytes{+kn, ka} = k
      do IO<Maybe<&2, List<&2, P.Entry>>>:
        s : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Secp.ecdsa.sign.words(kn, ka, hn, ha)
        d : Result<&1, &1, U32 & String, U32 & Array<U32>> <- ecdsa.der(s)
        return ecdsa.entry(d, pub, m)
    case Fail{_}:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})

def wpkh.sign(+key: List<&2, Nat>, +pub: List<&2, Nat>, +tx: Tx.Tx, +i: Nat, +m: List<&2, P.Entry>, r: Result<&1, &1, U32 & String, Addr.Script>, prev: Tx.TxOut) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match r:
    case Done{Addr.P2WPKH{+h}}:
      Tx.TxOut{+value, +script} = prev
      require(P.same(script, Addr.script(Addr.P2WPKH{h})), u =>
        do IO<Maybe<&2, List<&2, P.Entry>>>:
          digest : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip143(tx, i, Addr.script(Addr.P2PKH{h}), value, 1n)
          ecdsa.sign(digest, Tx.to_bytes(key), pub, m))
    case _:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})

def tap.signature(t: Nat, +sig: List<&2, Nat>) -> List<&2, Nat>:
  match t:
    case 0n:
      sig
    case _:
      Tx.cat(sig, [1n])

def tap.entry(r: Result<&1, &1, U32 & String, U32 & Array<U32>>, +t: Nat, +m: List<&2, P.Entry>) -> Maybe<&2, List<&2, P.Entry>>:
  match r:
    case Done{(+n, a)}:
      Some{P.in.add_tap_key_sig(m, tap.signature(t, Tx.of_bytes(Bytes.Bytes{n, a})))}
    case Fail{_}:
      None{}

def schnorr.words(k: Bytes.Bytes, hn: U32, ha: Array<U32>, aux: Bytes.Bytes) -> IO(Result<&1, &1, U32 & String, U32 & Array<U32>>):
  Bytes.Bytes{+kn, ka} = k
  Bytes.Bytes{+an, aa} = aux
  Secp.schnorr.sign.words(kn, ka, hn, ha, an, aa)

def schnorr.sign(k: Result<&1, &1, U32 & String, List<&2, Nat>>, h: Result<&1, &1, U32 & String, U32 & Array<U32>>, +t: Nat, +m: List<&2, P.Entry>) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match k h:
    case Done{+key} Done{(+hn, ha)}:
      do IO<Maybe<&2, List<&2, P.Entry>>>:
        s : Result<&1, &1, U32 & String, U32 & Array<U32>> <- schnorr.words(Tx.to_bytes(key), hn, ha, Tx.to_bytes(Addr.zeros(32n)))
        return tap.entry(s, t, m)
    case _ _:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})

def tap.sign(+key: List<&2, Nat>, +tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +script: List<&2, Nat>, +m: List<&2, P.Entry>, +t: Nat, r: Result<&1, &1, U32 & String, Addr.Script>) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match r:
    case Done{+s}:
      require(P.same(script, Addr.script(s)), u =>
        do IO<Maybe<&2, List<&2, P.Entry>>>:
          digest : Result<&1, &1, U32 & String, U32 & Array<U32>> <- Btc.sighash.bip341(tx, i, prevs, t, None{})
          tweaked : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.taproot.seckey(key, None{})
          schnorr.sign(tweaked, digest, t, m))
    case Fail{_}:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})

def internal.ok(+pub: List<&2, Nat>, key: Maybe<&2, List<&2, Nat>>) -> Bool:
  match key:
    case None{}:
      True{}
    case Some{+internal}:
      P.same(pub, internal)

def sign.key(+tap: Bool, +key: List<&2, Nat>, +pub: List<&2, Nat>, r: Result<&1, &1, U32 & String, List<&2, Nat>>, +tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +prev: Tx.TxOut, +m: List<&2, P.Entry>, +t: Nat) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match tap r:
    case False{} Done{+derived}:
      require(P.same(pub, derived), u =>
        do IO<Maybe<&2, List<&2, P.Entry>>>:
          script : Result<&1, &1, U32 & String, Addr.Script> <- Btc.p2wpkh.script(derived)
          wpkh.sign(key, derived, tx, i, m, script, prev))
    case True{} Done{Con{_, +derived}}:
      Tx.TxOut{_, +script} = prev
      require(P.same(pub, derived) && internal.ok(derived, P.in.tap_internal_key(m)) && Bool.not(P.has(m, [24n])), u =>
        do IO<Maybe<&2, List<&2, P.Entry>>>:
          expected : Result<&1, &1, U32 & String, Addr.Script> <- Btc.p2tr.script(derived, None{})
          tap.sign(key, tx, i, prevs, script, m, t, expected))
    case _ _:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})

def sign.child(+tap: Bool, +pub: List<&2, Nat>, r: Result<&1, &1, U32 & String, Bip.Ext>, +tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +prev: Tx.TxOut, +m: List<&2, P.Entry>, +t: Nat) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match r:
    case Done{Bip.Ext{_, _, _, _, _, Bip.Private{+key}}}:
      do IO<Maybe<&2, List<&2, P.Entry>>>:
        derived : Result<&1, &1, U32 & String, List<&2, Nat>> <- Btc.pubkey(key)
        sign.key(tap, key, pub, derived, tx, i, prevs, prev, m, t)
    case _:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})

def sign.input(+root: Bip.Ext, +tap: Bool, +pub: List<&2, Nat>, +steps: List<&2, Bip.Step>, +tx: Tx.Tx, +i: Nat, +prevs: List<&2, Tx.TxOut>, +prev: Tx.TxOut, +m: List<&2, P.Entry>, t0: Maybe<&2, Nat>) -> IO(Maybe<&2, List<&2, P.Entry>>):
  match t0:
    case None{}:
      IO.pure(Maybe<&2, List<&2, P.Entry>>, None{})
    case Some{+t}:
      do IO<Maybe<&2, List<&2, P.Entry>>>:
        child : Result<&1, &1, U32 & String, Bip.Ext> <- Btc.derive(steps, root)
        sign.child(tap, pub, child, tx, i, prevs, prev, m, t)

def prepend(r: Maybe<&2, List<&2, List<&2, P.Entry>>>, +m: List<&2, P.Entry>) -> Maybe<&2, List<&2, List<&2, P.Entry>>>:
  match r:
    case Some{+ms}:
      Some{Con{m, ms}}
    case None{}:
      None{}

def continue.input(r: Maybe<&2, List<&2, P.Entry>>, next: Bool -> IO(Maybe<&2, List<&2, List<&2, P.Entry>>>)) -> IO(Maybe<&2, List<&2, List<&2, P.Entry>>>):
  match r:
    case None{}:
      IO.pure(Maybe<&2, List<&2, List<&2, P.Entry>>>, None{})
    case Some{+m}:
      do IO<Maybe<&2, List<&2, List<&2, P.Entry>>>>:
        tail : Maybe<&2, List<&2, List<&2, P.Entry>>> <- next(True{})
        return prepend(tail, m)

def apply.choice(choice: Choice, +root: Bip.Ext, +tx: Tx.Tx, +prevs: List<&2, Tx.TxOut>, +prev: Tx.TxOut, +i: Nat, +seen: Bool, +m: List<&2, P.Entry>, next: Bool -> IO(Maybe<&2, List<&2, List<&2, P.Entry>>>)) -> IO(Maybe<&2, List<&2, List<&2, P.Entry>>>):
  match choice:
    case Skip{}:
      do IO<Maybe<&2, List<&2, List<&2, P.Entry>>>>:
        r : Maybe<&2, List<&2, List<&2, P.Entry>>> <- next(seen)
        return prepend(r, m)
    case Refuse{}:
      IO.pure(Maybe<&2, List<&2, List<&2, P.Entry>>>, None{})
    case Owned{+tap, +pub, +steps}:
      do IO<Maybe<&2, List<&2, List<&2, P.Entry>>>>:
        signed : Maybe<&2, List<&2, P.Entry>> <- sign.input(root, tap, pub, steps, tx, i, prevs, prev, m, sighash(tap, P.in.sighash_type(m)))
        continue.input(signed, next)

def sign.inputs(+root: Bip.Ext, +fp: List<&2, Nat>, ins: List<&2, List<&2, P.Entry>>, +tx: Tx.Tx, +prevs: List<&2, Tx.TxOut>, ps: List<&2, Tx.TxOut>, +i: Nat, +seen: Bool) -> IO(Maybe<&2, List<&2, List<&2, P.Entry>>>):
  match ins ps:
    case Nil{} Nil{}:
      match seen:
        case True{}:
          IO.pure(Maybe<&2, List<&2, List<&2, P.Entry>>>, Some{Nil{}})
        case False{}:
          IO.pure(Maybe<&2, List<&2, List<&2, P.Entry>>>, None{})
    case Con{+m, rest} Con{+prev, ps_rest}:
      +choice = tap.keys(P.in.tap_bip32_derivations(m), fp, segwit.keys(P.in.bip32_derivations(m), fp, Skip{}))
      apply.choice(choice, root, tx, prevs, prev, i, seen, m, seen2 => sign.inputs(root, fp, rest, tx, prevs, ps_rest, 1n+i, seen2))
    case _ _:
      IO.pure(Maybe<&2, List<&2, List<&2, P.Entry>>>, None{})

def signed.psbt(r: Maybe<&2, List<&2, List<&2, P.Entry>>>, +global: List<&2, P.Entry>, +outs: List<&2, List<&2, P.Entry>>) -> Maybe<&2, P.Psbt>:
  match r:
    case Some{+signed}:
      Some{P.Psbt{global, signed, outs}}
    case None{}:
      None{}

def sign(+root: Bip.Ext, +fp: List<&2, Nat>, +p: P.Psbt, +tx: Tx.Tx, +prevs: List<&2, Tx.TxOut>) -> IO(Maybe<&2, P.Psbt>):
  P.Psbt{+global, ins, +outs} = p
  do IO<Maybe<&2, P.Psbt>>:
    r : Maybe<&2, List<&2, List<&2, P.Entry>>> <- sign.inputs(root, fp, ins, tx, prevs, prevs, 0n, False{})
    return signed.psbt(r, global, outs)
