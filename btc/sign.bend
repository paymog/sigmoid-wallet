import Base
import ../input.bend as Input
import ./intent.bend as Intent
import ./path.bend as Path
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/derivation-program.bend as Derive
import ../bitcoin/psbt.bend as P
import ../bitcoin/tx.bend as Tx
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/address.bend as Addr
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp

def path(+tap: Bool, xs: List<&2, Nat>, +coin_type: Nat) -> Maybe<&2, List<&2, Bip.Step>>:
  match xs:
    case Con{+purpose, Con{+coin, Con{+account, Con{+branch, Con{+idx, Nil{}}}}}}:
      +hard = U32.to_nat(2147483648)
      +want = Bool.pick(Nat, tap, 86n, 84n)
      +ok = Nat.is_eq(purpose, Nat.add(hard, want)) && Nat.is_eq(coin, Nat.add(hard, coin_type)) && Nat.is_le(hard, account) && Nat.is_le(branch, 1n) && Nat.is_lt(idx, hard)
      Bool.pick(Maybe<&2, List<&2, Bip.Step>>, ok, Some{[Bip.Step{want, True{}}, Bip.Step{coin_type, True{}}, Bip.Step{Nat.sub(account, hard), True{}}, Bip.Step{branch, False{}}, Bip.Step{idx, False{}}]}, None{})
    case _:
      None{}

def choose(+tap: Bool, +pub: List<&2, Nat>, choice: Intent.Choice, steps: Maybe<&2, List<&2, Bip.Step>>) -> Intent.Choice:
  match choice steps:
    case Intent.Skip{} Some{+steps}:
      Intent.Owned{tap, pub, steps}
    case _ _:
      Intent.Refuse{}

def segwit.keys(ds: List<&2, P.Derivation>, +fp: List<&2, Nat>, +choice: Intent.Choice, +coin: Nat) -> Intent.Choice:
  match ds:
    case Nil{}:
      choice
    case Con{P.Derivation{+pub, P.Origin{+f, +indices}}, rest}:
      +next = Bool.pick(Intent.Choice, P.same(f, fp), choose(False{}, pub, choice, path(False{}, indices, coin)), choice)
      segwit.keys(rest, fp, next, coin)

def tap.choice(ours: Bool, leaves: List<&2, List<&2, Nat>>, +pub: List<&2, Nat>, +indices: List<&2, Nat>, choice: Intent.Choice, coin: Nat) -> Intent.Choice:
  match ours leaves:
    case True{} Nil{}:
      choose(True{}, pub, choice, path(True{}, indices, coin))
    case True{} _:
      Intent.Refuse{}
    case False{} _:
      choice

def tap.keys(ds: List<&2, P.TapDerivation>, +fp: List<&2, Nat>, choice: Intent.Choice, +coin: Nat) -> Intent.Choice:
  match ds:
    case Nil{}:
      choice
    case Con{P.TapDerivation{+pub, +leaves, P.Origin{+f, +indices}}, rest}:
      tap.keys(rest, fp, tap.choice(P.same(f, fp), leaves, pub, indices, choice, coin), coin)

type Job is Type:
  Keep{entries: List<&2, P.Entry>}
  Wpkh{entries: List<&2, P.Entry>, pub: List<&2, Nat>, steps: List<&2, Bip.Step>, digest: U32 & Array<U32>}
  Tap{entries: List<&2, P.Entry>, sighash: Nat, steps: List<&2, Bip.Step>, digest: U32 & Array<U32>}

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

def wpkh.prepare(s: Addr.Script, plan: Intent.Plan, i: Nat, steps: List<&2, Bip.Step>, pub: List<&2, Nat>, m: List<&2, P.Entry>) -> IO(Job):
  match s:
    case Addr.P2WPKH{+h}:
      do IO<Job>:
        pieces : List<&2, Sig.Piece> <- Input.require(List<&2, Sig.Piece>, Intent.preimage(plan, i, Intent.Witness{h}), "Wrong SegWit input script")
        digest : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Btc.sighash.v0(Some{pieces}))
        return Wpkh{m, pub, steps, digest}
    case _:
      IO.die(Job, 1, "Expected a P2WPKH script")

def prepare.tap(steps: List<&2, Bip.Step>, bound: Derive.Signer, plan: Intent.Plan, i: Nat, m: List<&2, P.Entry>, +t: Intent.Mode) -> IO(Job):
  Derive.Signer{_, output} = bound
  do IO<Job>:
    pieces : List<&2, Sig.Piece> <- Input.require(List<&2, Sig.Piece>, Intent.preimage(plan, i, Intent.Tap{output, t}), "Wrong Taproot input script")
    digest : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Btc.sighash.v1(Some{pieces}))
    return Tap{m, Intent.mode.byte(t), steps, digest}

def prepare.key(tap: Bool, steps: List<&2, Bip.Step>, +bound: Derive.Signer, +pub: List<&2, Nat>, plan: Intent.Plan, i: Nat, +m: List<&2, P.Entry>, +t: Intent.Mode) -> IO(Job):
  match tap:
    case False{}:
      Derive.Signer{_, +derived} = bound
      do IO<Job>:
        Input.check(P.same(pub, derived), "Wrong SegWit derivation key")
        script : Addr.Script <- IO.try(Addr.Script, Btc.p2wpkh.script(derived))
        wpkh.prepare(script, plan, i, steps, derived, m)
    case True{}:
      +x = List.drop(&2, Nat, Derive.public(bound), 1n)
      do IO<Job>:
        Input.check(P.same(pub, x) && internal.ok(x, P.in.tap_internal_key(m)), "Wrong Taproot derivation key")
        tweaked : Derive.Signer <- IO.try(Derive.Signer, Btc.taproot.signer(bound))
        prepare.tap(steps, tweaked, plan, i, m, t)

def owned(choice: Intent.Choice) -> Bool:
  match choice:
    case Intent.Owned{_, _, _}:
      True{}
    case _:
      False{}

def prepare.input(choice: Intent.Choice, root: Bip.Ext, +plan: Intent.Plan, +i: Nat, +m: List<&2, P.Entry>) -> IO(Job):
  match choice:
    case Intent.Skip{}:
      IO.pure(Job, Keep{m})
    case Intent.Refuse{}:
      IO.die(Job, 1, "Ambiguous input derivation or unsupported path for the selected network")
    case Intent.Owned{+tap, pub, +steps}:
      do IO<Job>:
        Input.check(Bool.not(signed.field(m)), "Owned input is already signed or finalized")
        Input.check(Bool.not(script.field(m)), "Unsupported script metadata on owned input")
        t : Intent.Mode <- Input.require(Intent.Mode, Intent.mode(tap, P.in.sighash_type(m)), "Unsupported sighash on owned input")
        child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(steps, root))
        bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(child))
        prepare.key(tap, steps, bound, pub, plan, i, m, t)

def prepare.inputs(ins: List<&2, List<&2, P.Entry>>, full: List<&2, Bool>, +root: Bip.Ext, +fp: List<&2, Nat>, +plan: Intent.Plan, +i: Nat, seen: Bool, coverage: Intent.Coverage, +coin: Nat) -> IO(List<Job>):
  match ins full:
    case Nil{} Nil{}:
      do IO<List<Job>>:
        Input.check(seen, "No matching input")
        Input.check(Intent.safe(coverage), "BIP143 requires full previous transactions for inputs this wallet does not sign")
        return []
    case Con{+m, rest} Con{checked, flags}:
      +choice = tap.keys(P.in.tap_bip32_derivations(m), fp, segwit.keys(P.in.bip32_derivations(m), fp, Intent.Skip{}, coin), coin)
      do IO<List<Job>>:
        job : Job <- prepare.input(choice, root, plan, i, m)
        tail : List<Job> <- prepare.inputs(rest, flags, root, fp, plan, 1n+i, Bool.or(seen, owned(choice)), Intent.coverage(coverage, choice, checked), coin)
        return job <> tail
    case _ _:
      IO.die(List<Job>, 1, "Wrong input count")

def script(tap: Bool, bound: Derive.Signer) -> IO(Addr.Script):
  match tap:
    case True{}:
      do IO<Addr.Script>:
        tweaked : Derive.Signer <- IO.try(Derive.Signer, Btc.taproot.signer(bound))
        return Addr.P2TR{Derive.public(tweaked)}
    case False{}:
      IO.try(Addr.Script, Btc.p2wpkh.script(Derive.public(bound)))

def change(choice: Intent.Choice, root: Bip.Ext, out: Tx.TxOut) -> IO(Bool):
  match choice:
    case Intent.Owned{+tap, pub, [+a, +b, +c, Bip.Step{1n, False{}}, +index]}:
      Tx.TxOut{_, raw} = out
      do IO<Bool>:
        child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive([a, b, c, Bip.Step{1n, False{}}, index], root))
        +bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(child))
        expected : Addr.Script <- script(tap, bound)
        key : List<&2, Nat> = List.drop(&2, Nat, Derive.public(bound), Bool.pick(Nat, tap, 1n, 0n))
        return P.same(pub, key) && P.same(raw, Addr.script(expected))
    case _:
      IO.pure(Bool, False{})

def outputs(outs: List<&2, Tx.TxOut>, maps: List<&2, List<&2, P.Entry>>, +root: Bip.Ext, +fp: List<&2, Nat>, +coin: Nat) -> IO(List<&2, Bool>):
  match outs maps:
    case Nil{} Nil{}:
      IO.pure(List<&2, Bool>, [])
    case Con{out, rest} Con{+m, tail}:
      choice = tap.keys(P.out.tap_bip32_derivations(m), fp, segwit.keys(P.out.bip32_derivations(m), fp, Intent.Skip{}, coin), coin)
      do IO<List<&2, Bool>>:
        flag : Bool <- change(choice, root, out)
        flags : List<&2, Bool> <- outputs(rest, tail, root, fp, coin)
        return flag <> flags
    case _ _:
      IO.die(List<&2, Bool>, 1, "Wrong output count")

type Prepared is Type:
  Prepared{jobs: List<Job>, change: List<&2, Bool>}

def prepare(+root: Bip.Ext, +fp: List<&2, Nat>, p: P.Psbt, reviewed: Intent.Reviewed, net: Addr.Network) -> IO(Prepared):
  P.Psbt{_, ins, outs} = p
  Intent.Reviewed{+plan, full} = reviewed
  +coin = Path.coin_type(net)
  do IO<Prepared>:
    jobs : List<Job> <- prepare.inputs(ins, full, root, fp, plan, 0n, False{}, Intent.Coverage{False{}, False{}}, coin)
    flags : List<&2, Bool> <- outputs(Intent.outputs(plan), outs, root, fp, coin)
    return Prepared{jobs, flags}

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

def ecdsa(key: Bytes.Bytes, hn: U32, ha: Array<U32>) -> IO(U32 & Array<U32>):
  Bytes.Bytes{kn, ka} = key
  IO.try(U32 & Array<U32>, Secp.ecdsa.sign.words(kn, ka, hn, ha))

def tap.bytes(key: Bytes.Bytes, hn: U32, ha: Array<U32>) -> IO(U32 & Array<U32>):
  Bytes.Bytes{kn, ka} = key
  schnorr(kn, ka, hn, ha, Tx.to_bytes(Addr.zeros(32n)))

def tap.sign(bound: Derive.Signer, hn: U32, ha: Array<U32>) -> IO(U32 & Array<U32>):
  Derive.Signer{secret, _} = bound
  tap.bytes(Tx.to_bytes(secret), hn, ha)

def sign.job(job: Job, root: Bip.Ext) -> IO(List<&2, P.Entry>):
  match job:
    case Keep{m}:
      IO.pure(List<&2, P.Entry>, m)
    case Wpkh{m, pub, steps, (hn, ha)}:
      do IO<List<&2, P.Entry>>:
        child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(steps, root))
        key : List<&2, Nat> <- Input.require(List<&2, Nat>, Bip.secret(child), "Expected private key")
        signed : U32 & Array<U32> <- ecdsa(Tx.to_bytes(key), hn, ha)
        encoded : U32 & Array<U32> <- der(signed)
        return P.in.add_partial_sig(m, pub, Tx.cat(octets(encoded), [1n]))
    case Tap{m, t, steps, (hn, ha)}:
      do IO<List<&2, P.Entry>>:
        child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(steps, root))
        bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(child))
        tweaked : Derive.Signer <- IO.try(Derive.Signer, Btc.taproot.signer(bound))
        signed : U32 & Array<U32> <- tap.sign(tweaked, hn, ha)
        return P.in.add_tap_key_sig(m, tap.signature(t, octets(signed)))

def sign.inputs(jobs: List<Job>, +root: Bip.Ext) -> IO(List<&2, List<&2, P.Entry>>):
  match jobs:
    case Nil{}:
      IO.pure(List<&2, List<&2, P.Entry>>, [])
    case Con{job, rest}:
      do IO<List<&2, List<&2, P.Entry>>>:
        m : List<&2, P.Entry> <- sign.job(job, root)
        tail : List<&2, List<&2, P.Entry>> <- sign.inputs(rest, root)
        return m <> tail

def send(p: P.Psbt, jobs: List<Job>, root: Bip.Ext) -> IO(Unit):
  P.Psbt{global, _, outs} = p
  do IO<Unit>:
    signed : List<&2, List<&2, P.Entry>> <- sign.inputs(jobs, root)
    IO.print(P.serialize.base64(P.Psbt{global, signed, outs}))
