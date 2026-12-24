import Base
import ./approval.bend as A
import ./returned.bend as R
import ./sigcheck.bend as Sigcheck
import ./store.bend as Store
import ./result.bend as Result
import ./progress.bend as C
import ../bitcoin/psbt.bend as P
import ./merge.bend as M
import ../input.bend as Input

def present(lines: List<&2, String>) -> List<&2, String>:
  match lines:
    case Nil{}:
      []
    case Con{+line, rest}:
      +tail = present(rest)
      Bool.pick(List<&2, String>, String.eq(line, ""), tail, line <> tail)

def start(saved: P.Psbt) -> M.Maps:
  P.Psbt{_, ins, _} = saved
  ins

def fold(+mode: A.Mode, lines: List<&2, String>, +saved: P.Psbt, acc: M.Maps) -> IO(M.Maps):
  match lines:
    case Nil{}:
      IO.pure(M.Maps, acc)
    case Con{line, rest}:
      do IO<M.Maps>:
        +partial : P.Psbt <- A.require(P.Psbt, mode, P.parse.base64(line), "Invalid partial PSBT")
        A.check(mode, P.v0.only(partial), "Expected PSBT v0")
        A.check(mode, C.has_signature(start(partial)), "No signatures in the partial PSBT")
        merged : M.Maps <- A.require(M.Maps, mode, M.merge(saved, acc, partial), "A partial PSBT differs from the saved plan, signs with a key outside it, uses another sighash type, or conflicts with another signature")
        fold(mode, rest, saved, merged)

def finish(saved: P.Psbt, merged: M.Maps) -> IO(Unit):
  P.Psbt{+g, +ins, +outs} = saved
  +out : P.Psbt = P.Psbt{g, merged, outs}
  do IO<Unit>:
    Input.check(R.accept(P.Psbt{g, ins, outs}, out), "Not enough signatures of distinct cosigners for an input")
    Sigcheck.verify(A.Human{}, P.Psbt{g, ins, outs}, out)
    IO.print(P.serialize.base64(out))

# Reads one partial PSBT for each line and prints the saved plan with every listed signature.
def run(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- Input.stdin()
    +db : U32 <- Store.plan(file, id, "plans")
    plan : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    Store.finish(db)
    +saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(plan), "Invalid saved PSBT")
    merged : M.Maps <- fold(A.Human{}, present(String.split(text, '\n')), saved, start(saved))
    finish(saved, merged)

def report(saved: P.Psbt, +out: P.Psbt, k: Nat, origins: List<&2, P.Derivation>, identity: String) -> String:
  "{\"identity\":" ++ Result.quote(identity) ++ ",\"threshold\":" ++ Nat.show(k) ++ ",\"complete\":" ++ C.complete(saved, out) ++ ",\"cosigners\":[" ++ C.rows(origins, start(out), "") ++ "]}"

def progress(saved: P.Psbt, text: String, identity: String) -> IO(Unit):
  match saved:
    case P.Psbt{+g, Con{+m, +rest}, +outs}:
      +plan : P.Psbt = P.Psbt{g, m <> rest, outs}
      do IO<Unit>:
        w : R.Octets <- A.require(R.Octets, A.Progress{}, P.get(m, [5n]), "Expected a multisig plan")
        merged : M.Maps <- fold(A.Progress{}, present(String.split(text, '\n')), plan, start(plan))
        +out : P.Psbt = P.Psbt{g, merged, outs}
        Sigcheck.verify(A.Progress{}, plan, out)
        IO.print(Result.encode(Result.Success{"cosigners", report(plan, out, R.threshold(w), P.in.bip32_derivations(m), identity)}))
    case _:
      A.fail(Unit, A.Progress{}, "Missing saved inputs")
