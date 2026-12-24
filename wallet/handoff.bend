import Base
import ./approval.bend as A
import ./broadcast.bend as Broadcast
import ./core.bend as Core
import ./combine.bend as Combine
import ./evm-submit.bend as Evm
import ./hyper-submit.bend as Hyper
import ./identity.bend as I
import ./plan.bend as Plan
import ./preflight.bend as Preflight
import ./result.bend as R
import ./sol-submit.bend as Sol
import ./store.bend as Store
import ../bitcoin/tx.bend as Tx
import ../bitcoin/psbt.bend as P
import ../input.bend as Input
import bend-kit-sqlite@0.1.0.2/sqlite.bend as SQL

def require(command: String, ok: Bool, message: String) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: R.fail(Unit, command, "usage", message)

def valid(value: Maybe<&2, U32>, port: String) -> Bool:
  match value:
    case Some{+n}: U32.is_lt(0, n) && U32.is_le(n, 65535) && String.eq(U32.show(n), port)
    case None{}: False{}

def validated(db: U32, mode: A.Mode, txid: String) -> IO(Unit):
  do IO<Unit>:
    R.sql(Unit, "validate-return", SQL.db.close(db))
    A.done(mode, txid, "prepared", "")

def broadcast(submit: Bool, +mode: A.Mode, +db: U32, file: String, +id: String, +network: String, port: String, cookie: String, signed: String, expected: Tx.Tx) -> IO(Unit):
  match submit:
    case False{}: validated(db, mode, "")
    case True{}:
      do IO<Unit>:
        +node : Core.Node <- Core.connect(network, port, cookie)
        raw : String <- Preflight.prepare(db, id, node, expected, signed)
        Broadcast.authorized(mode, db, file, id, network, node, raw)

def bitcoin(submit: Bool, +mode: A.Mode, +db: U32, file: String, +id: String, +network: String, port: String, cookie: String, +signed: String) -> IO(Unit):
  do IO<Unit>:
    parsed : P.Psbt & Tx.Tx <- Preflight.parse(mode, signed)
    expected : Tx.Tx <- Preflight.validate(mode, db, id, network, parsed)
    broadcast(submit, mode, db, file, id, network, port, cookie, signed, expected)

def account(submit: Bool, sol: Bool, mode: A.Mode, db: U32, file: String, id: String, port: String, signed: String, +hash: String) -> IO(Unit):
  match submit sol:
    case False{} _: validated(db, mode, hash)
    case True{} True{}: Sol.process(mode, Some{(hash, signed)}, True{}, db, file, id, port)
    case True{} False{}: Evm.process(mode, Some{(hash, signed)}, True{}, db, file, id, port)

def exchange(submit: Bool, mode: A.Mode, db: U32, file: String, id: String, port: String, main: Bool, signed: String) -> IO(Unit):
  match submit:
    case False{}: validated(db, mode, "")
    case True{}: Hyper.submit(mode, db, file, id, port, main, signed)

def dispatch(family: String, submit: Bool, +mode: A.Mode, +db: U32, file: String, +id: String, network: String, port: String, cookie: String, +signed: String) -> IO(Unit):
  match family:
    case "bitcoin":
      bitcoin(submit, mode, db, file, id, network, port, cookie, signed)
    case "solana":
      do IO<Unit>:
        hash : String <- Sol.validate(mode, db, id, signed)
        account(submit, True{}, mode, db, file, id, port, signed, hash)
    case "evm":
      do IO<Unit>:
        sender : String <- Store.scalar(db, "SELECT sender FROM evm_plans WHERE id=?", [id])
        hash : String <- Evm.validate(mode, db, id, sender, signed)
        account(submit, False{}, mode, db, file, id, port, signed, hash)
    case "hypercore":
      +main = String.eq(network, "mainnet")
      do IO<Unit>:
        sender : String <- Store.scalar(db, "SELECT sender FROM hyper_plans WHERE id=?", [id])
        text : String <- Hyper.checked(mode, db, id, main, sender, signed)
        exchange(submit, mode, db, file, id, port, main, text)
    case _:
      R.fail(Unit, A.command(mode), "unsupported", "Unknown plan family")

def local(progress: Bool, +identity: String, payload: String, family: String, +submit: Bool, db: U32, file: String, id: String, net: String, port: String, cookie: String, signed: String) -> IO(Unit):
  match progress:
    case True{}:
      do IO<Unit>:
        R.sql(Unit, "cosigners", SQL.db.close(db))
        require("cosigners", String.eq(family, "bitcoin"), "Expected a multisig plan")
        plan : P.Psbt <- A.require(P.Psbt, A.Progress{}, P.parse.base64(payload), "Invalid saved PSBT")
        Combine.progress(plan, signed, identity)
    case False{}:
      mode = Bool.pick(A.Mode, submit, A.Submit{identity}, A.Validate{identity})
      dispatch(family, submit, mode, db, file, id, net, port, cookie, signed)

def guard(saved: Plan.Saved, +submit: Bool, +command: String, db: U32, file: String, version: String, expected: String, profile: String, network: String, port: String, +cookie: String) -> IO(Unit):
  Plan.Saved{+family, owner, state, I.Plan{_, +net, _, id, payload}, _, _, +identity} = saved
  do IO<Unit>:
    require(command, I.accepts(version, expected, identity), "Wrong version or stale plan identity")
    require(command, String.eq(owner, profile) && String.eq(net, network), "Wrong profile or network")
    require(command, String.eq(state, "prepared"), "Plan is not prepared")
    require(command, Bool.not(submit) || Bool.pick(Bool, String.eq(family, "bitcoin"), Bool.not(String.is_empty(cookie)), String.is_empty(cookie)), "Only Bitcoin requires a cookie file")
    signed : String <- Input.stdin()
    local(String.eq(command, "cosigners"), identity, payload, family, submit, db, file, id, net, port, cookie, signed)

def open(submit: Bool, +db: U32, +command: String) -> IO(Unit):
  match submit:
    case True{}:
      do IO<Unit>:
        R.execute(db, command, "PRAGMA busy_timeout=5000")
        R.execute(db, command, "BEGIN IMMEDIATE")
    case False{}:
      do IO<Unit>:
        R.execute(db, command, "PRAGMA query_only=ON")
        R.execute(db, command, "BEGIN")

def request(+submit: Bool, +command: String, +file: String, version: String, +id: String, expected: String, profile: String, network: String, +port: String, cookie: String) -> IO(Unit):
  do IO<Unit>:
    require(command, Bool.not(String.is_empty(file) || String.eq(file, ":memory:")) && R.public(id, 64n), "Invalid file or plan name")
    require(command, Bool.not(submit) || valid(U32.read(port), port), "Invalid RPC port")
    f : File <- R.sql(File, command, File.open(file, "r"))
    File.close(f)
    +db : U32 <- R.sql(U32, command, SQL.db.open(file))
    open(submit, db, command)
    schema : String <- R.scalar(db, command, "SELECT CAST(user_version AS TEXT) FROM pragma_user_version", [])
    require(command, String.eq(schema, "1"), "Unsupported wallet database version")
    saved : Plan.Saved <- Plan.load(db, command, id)
    guard(saved, submit, command, db, file, version, expected, profile, network, port, cookie)

def run(+command: String, file: String, args: List<String>) -> IO(Unit):
  match args:
    case [v, id, identity, profile, net]:
      do IO<Unit>:
        require(command, String.eq(command, "validate-return") || String.eq(command, "cosigners"), "Submission requires a port")
        request(False{}, command, file, v, id, identity, profile, net, "", "")
    case [v, id, identity, profile, net, port]:
      do IO<Unit>:
        require(command, String.eq(command, "submit-plan"), "Validation takes no port")
        request(True{}, command, file, v, id, identity, profile, net, port, "")
    case [v, id, identity, profile, net, port, +cookie]:
      do IO<Unit>:
        require(command, String.eq(command, "submit-plan") && Bool.not(String.is_empty(cookie)), "Invalid submission arguments")
        request(True{}, command, file, v, id, identity, profile, net, port, cookie)
    case _:
      R.fail(Unit, command, "usage", "Expected VERSION NAME IDENTITY PROFILE NETWORK and submission options")
