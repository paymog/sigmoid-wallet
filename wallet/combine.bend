import Base
import ./returned.bend as R
import ./sigcheck.bend as Sigcheck
import ./store.bend as Store
import ./tracking.bend as Tracking
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as I
import ../input.bend as Input

def Maps() -> Data:
  List<&2, List<&2, P.Entry>>

def conflict(existing: Maybe<&2, R.Octets>, sig: R.Octets) -> Bool:
  match existing:
    case None{}:
      False{}
    case Some{old}:
      Bool.not(P.same(old, sig))

# Adds signatures to one merged input. A key outside the saved plan, another sighash type, or a
# second, different signature of one key gives None.
def add(sigs: List<&2, P.PartialSig>, +allowed: List<&2, R.Octets>, acc: Maybe<&2, List<&2, P.Entry>>) -> Maybe<&2, List<&2, P.Entry>>:
  match sigs acc:
    case Nil{} None{}:
      None{}
    case Nil{} Some{m}:
      Some{m}
    case Con{_, _} None{}:
      None{}
    case Con{P.PartialSig{+pk, +sig}, rest} Some{+m}:
      ok = Bool.and(R.listed(pk, allowed), Bool.and(R.all_flag(R.last(sig, None{})), Bool.not(conflict(P.get(m, 2n <> pk), sig))))
      add(rest, allowed, Bool.pick(Maybe<&2, List<&2, P.Entry>>, ok, Some{P.in.add_partial_sig(m, pk, sig)}, None{}))

def cons(head: Maybe<&2, List<&2, P.Entry>>, tail: Maybe<&2, Maps>) -> Maybe<&2, Maps>:
  match head tail:
    case Some{m} Some{ms}:
      Some{m <> ms}
    case _ _:
      None{}

# ss holds the saved inputs, acc the merged ones and rs the returned ones.
def inputs(ss: Maps, acc: Maps, rs: Maps) -> Maybe<&2, Maps>:
  match ss acc rs:
    case Nil{} Nil{} Nil{}:
      Some{[]}
    case Con{s, st} Con{a, at} Con{+r, rt}:
      +kind = P.is_some(I.Mode, I.mode(False{}, P.in.sighash_type(r)))
      cons(add(P.in.partial_sigs(r), R.keys(P.in.bip32_derivations(s)), Bool.pick(Maybe<&2, List<&2, P.Entry>>, kind, Some{a}, None{})), inputs(st, at, rt))
    case _ _ _:
      None{}

# Signatures are merged only from a PSBT with the saved unsigned transaction.
def merge(saved: P.Psbt, acc: Maps, returned: P.Psbt) -> Maybe<&2, Maps>:
  match saved returned:
    case P.Psbt{+g1, +i1, +o1} P.Psbt{+g2, +i2, +o2}:
      Bool.pick(Unit -> Maybe<&2, Maps>, R.agree(P.tx(P.Psbt{g1, i1, o1}), P.tx(P.Psbt{g2, i2, o2})), _ => inputs(i1, acc, i2), _ => None{})(Unit{})

def present(lines: List<&2, String>) -> List<&2, String>:
  match lines:
    case Nil{}:
      []
    case Con{+line, rest}:
      +tail = present(rest)
      Bool.pick(List<&2, String>, String.eq(line, ""), tail, line <> tail)

def fold(lines: List<&2, String>, +saved: P.Psbt, acc: Maps) -> IO(Maps):
  match lines:
    case Nil{}:
      IO.pure(Maps, acc)
    case Con{line, rest}:
      do IO<Maps>:
        +partial : P.Psbt <- Input.require(P.Psbt, P.parse.base64(line), "Invalid partial PSBT")
        Input.check(P.v0.only(partial), "Expected PSBT v0")
        merged : Maps <- Input.require(Maps, merge(saved, acc, partial), "A partial PSBT differs from the saved plan, signs with a key outside it, uses another sighash type, or conflicts with another signature")
        fold(rest, saved, merged)

def start(saved: P.Psbt) -> Maps:
  P.Psbt{_, ins, _} = saved
  ins

def finish(saved: P.Psbt, merged: Maps) -> IO(Unit):
  P.Psbt{+g, +ins, +outs} = saved
  +out : P.Psbt = P.Psbt{g, merged, outs}
  do IO<Unit>:
    Input.check(R.accept(P.Psbt{g, ins, outs}, out), "Not enough signatures of distinct cosigners for an input")
    Sigcheck.verify(P.Psbt{g, ins, outs}, out)
    IO.print(P.serialize.base64(out))

# Reads one partial PSBT for each line and prints the saved plan with every listed signature.
def run(file: String, +id: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- Input.stdin()
    +db : U32 <- Store.open(file)
    Tracking.schema(db)
    plan : String <- Store.scalar(db, "SELECT psbt FROM plans WHERE id=? AND state='prepared'", [id])
    Store.finish(db)
    +saved : P.Psbt <- Input.require(P.Psbt, P.parse.base64(plan), "Invalid saved PSBT")
    merged : Maps <- fold(present(String.split(text, '\n')), saved, start(saved))
    finish(saved, merged)
