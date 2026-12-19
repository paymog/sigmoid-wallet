import Base
import ./keypath.bend as K
import ./multi-proof.bend as MP
import ./preflight-proof.bend as PF
import ../bitcoin/PROOF.bend as R
import ../bitcoin/psbt.bend as P
import bend-mathlib@0.8.0.0/nat.bend as N

def Origins() -> Data:
  List<&2, P.Derivation>

def Entries() -> Data:
  List<&2, P.Entry>

def count(ds: Origins) -> Nat:
  List.length(&2, P.Derivation, ds)

def member(x: P.Derivation, ds: Origins) -> Data:
  match ds:
    case Nil{}:
      Empty
    case Con{d, rest}:
      Either<&2, &2, {x == d : P.Derivation}, member(x, rest)>

def remove(+ds: Origins, +x: P.Derivation, at: member(x, ds)) -> Origins:
  match ds:
    case Nil{}:
      match at:
    case Con{+d, +rest}:
      match at:
        case Inl{_}:
          rest
        case Inr{tail}:
          d <> remove(rest, x, tail)

def shorter(+ds: Origins, +x: P.Derivation, +at: member(x, ds)) -> {count(ds) == 1n+count(remove(ds, x, at)) : Nat}:
  match ds:
    case Nil{}:
      match at:
    case Con{d, +rest}:
      match at:
        case Inl{_}:
          {==}
        case Inr{+tail}:
          %shorter(rest, x, tail) : {1n+count(rest) == 1n+_ : Nat}
          {==}

def swap(y: P.Derivation, x: P.Derivation, d: P.Derivation, rest: Origins, h: member(y, x <> rest)) -> member(y, x <> d <> rest):
  match h:
    case Inl{here}:
      Inl{here}
    case Inr{tail}:
      Inr{Inr{tail}}

def split(+ds: Origins, +x: P.Derivation, +at: member(x, ds), +y: P.Derivation, hit: member(y, ds)) -> member(y, x <> remove(ds, x, at)):
  match ds:
    case Nil{}:
      match at:
    case Con{+d, +rest}:
      match at:
        case Inl{eq}:
          %Equal.sym(P.Derivation, x, d, eq) : member(y, _ <> rest)
          hit
        case Inr{+tail}:
          match hit:
            case Inl{here}:
              Inr{Inl{here}}
            case Inr{there}:
              swap(y, x, d, remove(rest, x, tail), split(rest, x, tail, y, there))

def covered(ds: Origins, es: Entries) -> Type:
  match es:
    case Nil{}:
      Unit
    case Con{P.Entry{pub, raw}, rest}:
      &o:P.Origin -> {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>} & member(P.Derivation{pub, o}, ds) & covered(ds, rest)

def listed(y: P.Derivation, es: Entries) -> Data:
  match es:
    case Nil{}:
      Empty
    case Con{P.Entry{pub, raw}, rest}:
      Either<&2, &2, +Sigma<P.Origin, o => +Sigma<{P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>}, _ => {y == P.Derivation{pub, o} : P.Derivation}>>, listed(y, rest)>

def pubkey(d: P.Derivation) -> K.Octets:
  P.Derivation{pub, _} = d
  pub

def retain(+pub: K.Octets, +o: P.Origin, +other: K.Octets, +p: P.Origin, +ds: Origins, ne: {pub != other : K.Octets}, hit: member(P.Derivation{other, p}, P.Derivation{pub, o} <> ds)) -> member(P.Derivation{other, p}, ds):
  match hit:
    case Inl{eq}:
      clash = Equal.cong(P.Derivation, K.Octets, pubkey, P.Derivation{other, p}, P.Derivation{pub, o}, eq)
      Empty.absurd(member(P.Derivation{other, p}, ds), ne(Equal.sym(K.Octets, other, pub, clash)))
    case Inr{tail}:
      tail

def others(+es: Entries, +ds: Origins, +pub: K.Octets, +o: P.Origin, +at: member(P.Derivation{pub, o}, ds), apart: MP.apart(pub, K.keys(es)), all: covered(ds, es)) -> covered(remove(ds, P.Derivation{pub, o}, at), es):
  match es:
    case Nil{}:
      Unit{}
    case Con{P.Entry{+other, raw}, +rest}:
      (ne, tail) = apart
      (+p, (read, (hit, more))) = all
      +x = {P.Derivation{pub, o} : P.Derivation}
      kept = retain(pub, o, other, p, remove(ds, x, at), ne, split(ds, x, at, P.Derivation{other, p}, hit))
      (p, (read, (kept, others(rest, ds, pub, o, at, tail, more))))

def include(+y: P.Derivation, +pub: K.Octets, +raw: K.Octets, +o: P.Origin, +rest: Entries, +ds: Origins, read: {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>}, hit: member(y, P.Derivation{pub, o} <> ds), more: member(y, ds) -> listed(y, rest)) -> listed(y, P.Entry{pub, raw} <> rest):
  match hit:
    case Inl{eq}:
      Inl{(o, (read, eq))}
    case Inr{tail}:
      Inr{more(tail)}

# Remove one distinct expected key at a time. Equal counts leave no room for another origin.
def exhaustive(+es: Entries, +ds: Origins, unique: MP.nodup(K.keys(es)), all: covered(ds, es), size: {count(ds) == List.length(&2, P.Entry, es) : Nat}, +y: P.Derivation, hit: member(y, ds)) -> listed(y, es):
  match es:
    case Nil{}:
      match ds:
        case Nil{}:
          match hit:
        case Con{d, +rest}:
          N.succ_ne_zero(count(rest))(size)
    case Con{P.Entry{+pub, +raw}, +rest}:
      (apart, tail) = unique
      (+o, (read, (+at, more))) = all
      +x = {P.Derivation{pub, o} : P.Derivation}
      +left = remove(ds, x, at)
      +n = List.length(&2, P.Entry, rest)
      eq = N.succ_inj(count(left), n, Equal.trans(Nat, 1n+count(left), count(ds), 1n+n, Equal.sym(Nat, count(ds), 1n+count(left), shorter(ds, x, at)), size))
      include(y, pub, raw, o, rest, left, read, split(ds, x, at, y, hit), h => exhaustive(rest, left, tail, others(rest, ds, pub, o, at, apart, more), eq, y, h))

def skip_origin(found: Maybe<&2, P.Origin>, pub: K.Octets, d: P.Derivation, ds: Origins, hit: member(d, ds)) -> member(d, P.derivation.of(pub, found, ds)):
  match found:
    case None{}:
      hit
    case Some{o}:
      Inr{hit}

def skip(typed: Bool, k: K.Octets, v: K.Octets, d: P.Derivation, rest: Entries, hit: member(d, P.derivations.of(rest))) ->
  member(d, P.derivations.of(Bool.pick(Entries, typed, P.Entry{k, v} <> rest, rest))):
  match typed:
    case False{}:
      hit
    case True{}:
      skip_origin(P.origin.read(v), P.keydata(k), d, P.derivations.of(rest), hit)

def found(+ty: Nat, +pub: K.Octets, +raw: K.Octets, +o: P.Origin, +rest: Entries, read: {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>}) ->
  member(P.Derivation{pub, o}, P.derivations.of(P.of.type(ty, P.Entry{ty <> pub, raw} <> rest))):
  +tail = P.of.type(ty, rest)
  %Equal.sym(Bool, Nat.is_eq(ty, ty), True{}, N.is_eq_refl(ty)) : member(P.Derivation{pub, o}, P.derivations.of(Bool.pick(Entries, _, P.Entry{ty <> pub, raw} <> tail, tail)))
  %Equal.sym(Maybe<&2, P.Origin>, P.origin.read(raw), Some{o}, read) : member(P.Derivation{pub, o}, P.derivation.of(pub, _, P.derivations.of(tail)))
  Inl{{==}}

def lookup_step(same: Bool, +ty: Nat, +pub: K.Octets, +raw: K.Octets, +o: P.Origin, +k: K.Octets, +v: K.Octets, +rest: Entries,
  test: {P.same(k, ty <> pub) == same : Bool}, value: {Bool.pick(Maybe<&2, K.Octets>, same, Some{v}, P.get(rest, ty <> pub)) == Some{raw} : Maybe<&2, K.Octets>},
  read: {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>},
  next: {P.get(rest, ty <> pub) == Some{raw} : Maybe<&2, K.Octets>} -> member(P.Derivation{pub, o}, P.derivations.of(P.of.type(ty, rest)))) ->
  member(P.Derivation{pub, o}, P.derivations.of(P.of.type(ty, P.Entry{k, v} <> rest))):
  match same:
    case True{}:
      %Equal.sym(K.Octets, k, ty <> pub, PF.equal(k, ty <> pub, test)) : member(P.Derivation{pub, o}, P.derivations.of(P.of.type(ty, P.Entry{_, v} <> rest)))
      %Equal.sym(K.Octets, v, raw, R.some_inj(K.Octets, v, v, raw, value)) : member(P.Derivation{pub, o}, P.derivations.of(P.of.type(ty, P.Entry{ty <> pub, _} <> rest)))
      found(ty, pub, raw, o, rest, read)
    case False{}:
      skip(P.typed(ty, k), k, v, P.Derivation{pub, o}, P.of.type(ty, rest), next(value))

def lookup(+m: Entries, +ty: Nat, +pub: K.Octets, +raw: K.Octets, +o: P.Origin, value: {P.get(m, ty <> pub) == Some{raw} : Maybe<&2, K.Octets>}, +read: {P.origin.read(raw) == Some{o} : Maybe<&2, P.Origin>}) ->
  member(P.Derivation{pub, o}, P.derivations.of(P.of.type(ty, m))):
  match m:
    case Nil{}:
      Empty.absurd(member(P.Derivation{pub, o}, []), R.none_some(K.Octets, raw, value))
    case Con{P.Entry{+k, +v}, +rest}:
      lookup_step(P.same(k, ty <> pub), ty, pub, raw, o, k, v, rest, {==}, value, read, h => lookup(rest, ty, pub, raw, o, h, read))
