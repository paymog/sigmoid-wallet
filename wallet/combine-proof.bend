import Base
import ./progress.bend as C
import ./returned.bend as R
import ./returned-proof.bend as RP
import ../bitcoin/psbt.bend as P

def flag(+b: Bool) -> {String.eq(Bool.pick(String, b, "true", "false"), "true") == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def completion(+saved: P.Psbt, +out: P.Psbt) -> {String.eq(C.complete(saved, out), "true") == R.accept(saved, out) : Bool}:
  flag(R.accept(saved, out))

law threshold:
  for +saved: P.Psbt
  for +out: P.Psbt
  for h: {String.eq(C.complete(saved, out), "true") == True{} : Bool}
  RP.accepted(saved, out)

def threshold(saved, out, h):
  RP.returned_signatures(saved, out, Equal.trans(Bool, R.accept(saved, out), String.eq(C.complete(saved, out), "true"), True{}, Equal.sym(Bool, String.eq(C.complete(saved, out), "true"), R.accept(saved, out), completion(saved, out)), h))
