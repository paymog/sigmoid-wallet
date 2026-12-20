import Base
import ../input.bend as Input
import ./descriptor.bend as Descriptor
import ./intent.bend as Intent
import ./spend.bend as Spend
import ./review.bend as Review
import ./sign.bend as Sign
import ./threshold.bend as T
import ../wallet/multi.bend as M
import ../wallet/multikeys.bend as MK
import ../wallet/keypath.bend as K
import ../wallet/psbt.bend as B
import ../wallet/public.bend as Public
import ../bitcoin/bitcoin.bend as Btc
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import ../bitcoin/derivation-program.bend as Derive
import ../bitcoin/psbt.bend as P
import ../bitcoin/sighash.bend as Sig
import ../bitcoin/tx.bend as Tx

# The enrolled account and this signer's place in it.
type Account is Data:
  Account{k: Nat, keys: List<&2, MK.Account>, fp: T.Octets, origin: List<&2, Nat>, steps: List<&2, Bip.Step>}

def roster(cs: List<&2, M.Cosigner>) -> String:
  match cs:
    case Nil{}:
      ""
    case Con{M.Cosigner{fp, _, _}, rest}:
      " " ++ fp ++ roster(rest)

def steps(numbers: List<&2, Nat>) -> List<&2, Bip.Step>:
  match numbers:
    case Nil{}:
      []
    case Con{+n, rest}:
      +hard = Nat.is_le(2147483648n, n)
      Bip.Step{Bool.pick(Nat, hard, Nat.sub(n, 2147483648n), n), hard} <> steps(rest)

# The cosigner entry with this signer's master fingerprint. Two such entries are refused.
def own(keys: List<&2, MK.Account>, +fp: T.Octets, found: Maybe<&2, MK.Account>) -> IO(MK.Account):
  match keys found:
    case Nil{} Some{account}:
      IO.pure(MK.Account, account)
    case Nil{} None{}:
      IO.die(MK.Account, 1, "This signer is not a cosigner of the descriptor")
    case Con{MK.Account{root, +origin}, rest} None{}:
      own(rest, fp, Bool.pick(Maybe<&2, MK.Account>, P.same(List.take(&2, Nat, origin, 4n), fp), Some{MK.Account{root, origin}}, None{}))
    case Con{MK.Account{root, +origin}, rest} Some{account}:
      do IO<MK.Account>:
        Input.check(Bool.not(P.same(List.take(&2, Nat, origin, 4n), fp)), "Two cosigners have this signer's fingerprint")
        own(rest, fp, Some{account})

def account_pub(account: MK.Account) -> T.Octets:
  MK.Account{Public.Public{pub, _}, _} = account
  pub

def member(origin: Maybe<&2, P.Origin>, expected: T.Octets, +k: Nat, +keys: List<&2, MK.Account>, +fp: T.Octets, root: Bip.Ext) -> IO(Account):
  match origin:
    case None{}:
      IO.die(Account, 1, "Invalid cosigner origin")
    case Some{P.Origin{_, +numbers}}:
      +path = steps(numbers)
      do IO<Account>:
        child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(path, root))
        bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(child))
        Input.check(P.same(Derive.public(bound), expected), "This signer is not a cosigner of the descriptor")
        return Account{k, keys, fp, numbers, path}

def origin(account: MK.Account) -> Maybe<&2, P.Origin>:
  MK.Account{_, bytes} = account
  P.origin.read(bytes)

def enroll.parsed(p: M.Parsed, desc: String, net: Addr.Network, +fp: T.Octets, root: Bip.Ext) -> IO(Account):
  M.Parsed{+k, +cs} = p
  do IO<Account>:
    Input.check(String.eq(desc, Descriptor.sum(M.body(k, cs, "0"))), "Expected the checksummed receive descriptor of the multisig account")
    +keys : List<&2, MK.Account> <- MK.accounts(cs, net)
    Input.check(M.policy(k, MK.pubs(keys)), "Expected 2 to 15 distinct cosigner keys and a threshold from 1 to the key count")
    IO.print_err("Multisig: " ++ Nat.show(k) ++ " of " ++ Nat.show(List.length(&2, MK.Account, keys)) ++ " signatures. Cosigners:" ++ roster(cs))
    +mine : MK.Account <- own(keys, fp, None{})
    member(origin(mine), account_pub(mine), k, keys, fp, root)

# Checks the descriptor and that this signer holds one of its cosigner keys.
def enroll(+desc: String, net: Addr.Network, fp: T.Octets, root: Bip.Ext) -> IO(Account):
  do IO<Account>:
    Input.check(Nat.is_le(String.length(desc), 2600n), "Descriptor too long")
    parsed : M.Parsed <- Input.require(M.Parsed, M.parse(desc), "Expected wsh(sortedmulti(K,[ORIGIN]XPUB/0/*,...))")
    enroll.parsed(parsed, desc, net, fp, root)

# The first receive address commits to the threshold and the sorted keys, in any key order.
def fingerprint(account: Account, net: Addr.Network) -> IO(String):
  Account{k, keys, _, _, _} = account
  do IO<String>:
    key : B.Key <- MK.key(k, keys, 0n, 0n)
    return MK.address(net, key)

def job(key: B.Key, +m: List<&2, P.Entry>, prev: Tx.TxOut, pub: T.Octets, +mine: T.Octets, plan: Intent.Plan, i: Nat, path: List<&2, Bip.Step>) -> IO(Sign.Job):
  B.OriginKey{_, first, _, spk, +witness, others} = key
  do IO<Sign.Job>:
    Input.check(P.same(pub, mine) && T.listed(mine, first <> K.keys(others)), "Wrong multisig derivation key")
    Input.check(T.admit(m, prev, spk, witness, mine), "Input does not spend the enrolled multisig script, is already signed by this key, or uses an unsupported sighash")
    pieces : List<&2, Sig.Piece> <- Input.require(List<&2, Sig.Piece>, T.message(plan, i, witness), "Wrong multisig input")
    digest : U32 & Array<U32> <- IO.try(U32 & Array<U32>, Btc.sighash.v0(Some{pieces}))
    return Sign.Wpkh{m, mine, path, digest}

def input(found: T.Found, account: Account, root: Bip.Ext, +plan: Intent.Plan, +i: Nat, m: List<&2, P.Entry>) -> IO(Sign.Job):
  match found:
    case T.Absent{}:
      IO.die(Sign.Job, 1, "Input is not part of the enrolled multisig account")
    case T.Invalid{}:
      IO.die(Sign.Job, 1, "Ambiguous or foreign key origin on a multisig input")
    case T.Mine{pub, T.Position{+branch, +index}}:
      Account{k, keys, _, _, base} = account
      +path = List.append(&2, Bip.Step, base, [Bip.Step{branch, False{}}, Bip.Step{index, False{}}])
      do IO<Sign.Job>:
        key : B.Key <- MK.key(k, keys, branch, index)
        child : Bip.Ext <- IO.try(Bip.Ext, Btc.derive(path, root))
        bound : Derive.Signer <- IO.try(Derive.Signer, Btc.signer(child))
        prev : Tx.TxOut <- Input.require(Tx.TxOut, Sig.at(Tx.TxOut, Intent.spent(plan), i), "Missing previous output")
        job(key, m, prev, pub, Derive.public(bound), plan, i, path)

def claimed(account: Account, ds: List<&2, P.Derivation>) -> T.Found:
  Account{_, _, fp, numbers, _} = account
  T.mine(ds, fp, numbers, T.Absent{})

def inputs(ins: List<&2, List<&2, P.Entry>>, +account: Account, +root: Bip.Ext, +plan: Intent.Plan, +i: Nat) -> IO(List<Sign.Job>):
  match ins:
    case Nil{}:
      IO.pure(List<Sign.Job>, [])
    case Con{+m, rest}:
      do IO<List<Sign.Job>>:
        head : Sign.Job <- input(claimed(account, P.in.bip32_derivations(m)), account, root, plan, i, m)
        tail : List<Sign.Job> <- inputs(rest, account, root, plan, 1n+i)
        return head <> tail

def output(found: T.Found, account: Account) -> IO(Spend.Derived):
  match found:
    case T.Absent{}:
      IO.pure(Spend.Derived, Spend.External{})
    case T.Invalid{}:
      IO.die(Spend.Derived, 1, "Ambiguous or foreign key origin on an output")
    case T.Mine{_, T.Position{+branch, index}}:
      Account{k, keys, _, _, _} = account
      do IO<Spend.Derived>:
        key : B.Key <- MK.key(k, keys, branch, index)
        return Spend.Multi{branch, B.script(key)}

def outputs(maps: List<&2, List<&2, P.Entry>>, +account: Account) -> IO(Spend.Keys):
  match maps:
    case Nil{}: IO.pure(Spend.Keys, [])
    case Con{m, tail}:
      do IO<Spend.Keys>:
        key : Spend.Derived <- output(claimed(account, P.out.bip32_derivations(m)), account)
        keys : Spend.Keys <- outputs(tail, account)
        return key <> keys

def report(outs: List<&2, Tx.TxOut>, keys: Spend.Keys, +i: Nat) -> IO(Unit):
  match outs keys:
    case Nil{} Nil{}: IO.pure(Unit, Unit{})
    case Con{_, rest} Con{Spend.External{}, ks}: report(rest, ks, 1n+i)
    case Con{out, rest} Con{+key, ks}:
      do IO<Unit>:
        Input.check(Spend.owns(T.script_of(out), key), "Output claims the multisig account but pays another script")
        IO.print_err("Output " ++ Nat.show(i) ++ " is change of this multisig account")
        report(rest, ks, 1n+i)
    case _ _: IO.die(Unit, 1, "Wrong output count")

def prepare(root: Bip.Ext, p: P.Psbt, reviewed: Intent.Reviewed, account: Account, keys: Spend.Keys) -> IO(List<Sign.Job>):
  P.Psbt{_, ins, _} = p
  Intent.Reviewed{+plan, full} = reviewed
  do IO<List<Sign.Job>>:
    Input.check(Review.fee.verified(full), "Multisig signing requires the full previous transaction of every input")
    jobs : List<Sign.Job> <- inputs(ins, account, root, plan, 0n)
    report(Intent.outputs(plan), keys, 1n)
    return jobs
