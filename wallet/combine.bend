import Base
import ./approval.bend as A
import ./returned.bend as R
import ./sigcheck.bend as Sigcheck
import ./store.bend as Store
import ./tracking.bend as Tracking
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

def fold(lines: List<&2, String>, +saved: P.Psbt, acc: M.Maps) -> IO(M.Maps):
  match lines:
    case Nil{}:
      IO.pure(M.Maps, acc)
    case Con{line, rest}:
      do IO<M.Maps>:
        +partial : P.Psbt <- Input.require(P.Psbt, P.parse.base64(line), "Invalid partial PSBT")
        Input.check(P.v0.only(partial), "Expected PSBT v0")
        merged : M.Maps <- Input.require(M.Maps, M.merge(saved, acc, partial), "A partial PSBT differs from the saved plan, signs with a key outside it, uses another sighash type, or conflicts with another signature")
        fold(rest, saved, merged)

def start(saved: P.Psbt) -> M.Maps:
  P.Psbt{_, ins, _} = saved
  ins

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
    Tracking.schema(db)
    plan : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    Store.finish(db)
    +saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(plan), "Invalid saved PSBT")
    merged : M.Maps <- fold(present(String.split(text, '\n')), saved, start(saved))
    finish(saved, merged)
