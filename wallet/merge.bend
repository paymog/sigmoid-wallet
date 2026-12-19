import Base
import ./returned.bend as R
import ../bitcoin/psbt.bend as P
import ../btc/intent.bend as I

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
