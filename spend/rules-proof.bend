import Base
import ./rules.bend as R
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/string.bend as S

def Lines() -> Data:
  List<&2, String>

def choose(b: Bool, yes: Type, no: Type) -> Type:
  match b:
    case True{}:
      yes
    case False{}:
      no

def empty(+s: String) -> {s ++ "" == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{+c, +rest}:
      Equal.cong(String, String, t => SCon{c, t}, rest ++ "", rest, empty(rest))

def push(c: Char, +xs: Lines, cut: Bool, +keep: {Bool.not(cut) == True{} : Bool}) ->
  {String.split.fin(c, xs, cut) == String.split.push(c, xs) : Lines}:
  match cut:
    case False{}:
      {==}
    case True{}:
      %keep : choose(_, {String.split.fin(c, xs, True{}) == String.split.push(c, xs) : Lines}, Unit)
      Unit{}

def prefix(+s: String, +tail: String, +x: String, +xs: Lines, +safe: {R.clean(s) == True{} : Bool}, +end: {String.lines(tail) == x <> xs : Lines}) ->
  {String.lines(s ++ tail) == (s ++ x) <> xs : Lines}:
  match s:
    case SNil{}:
      end
    case SCon{+c, +rest}:
      +keep = Bool.not(Char.is_eq(c, '\n'))
      +ih = prefix(rest, tail, x, xs, B.eq_true_of_and_right(keep, R.clean(rest), safe), end)
      Equal.trans(Lines, String.lines(SCon{c, rest ++ tail}), String.split.push(c, String.lines(rest ++ tail)), SCon{c, rest ++ x} <> xs,
        push(c, String.lines(rest ++ tail), Char.is_eq(c, '\n'), B.eq_true_of_and_left(keep, R.clean(rest), safe)),
        Equal.cong(Lines, Lines, ys => String.split.push(c, ys), String.lines(rest ++ tail), (rest ++ x) <> xs, ih))

def join(+xs: Lines, +x: String, +safe: {R.safe(x <> xs) == True{} : Bool}) ->
  {String.lines(String.join(x <> xs, "\n")) == x <> xs : Lines}:
  match xs:
    case Nil{}:
      +ok = B.eq_true_of_and_left(R.clean(x), True{}, safe)
      +e = prefix(x, "", "", [], ok, {==})
      Equal.trans(Lines, String.lines(x), String.lines(x ++ ""), [x],
        Equal.cong(String, Lines, String.lines, x, x ++ "", Equal.sym(String, x ++ "", x, empty(x))),
        Equal.trans(Lines, String.lines(x ++ ""), [x ++ ""], [x], e, Equal.cong(String, Lines, s => [s], x ++ "", x, empty(x))))
    case +y <> +ys:
      +tail = String.join(y <> ys, "\n")
      +e = join(ys, y, B.eq_true_of_and_right(R.clean(x), R.safe(y <> ys), safe))
      +cut = Equal.cong(Lines, Lines, l => "" <> l, String.lines(tail), y <> ys, e)
      +p = prefix(x, "\n" ++ tail, "", y <> ys, B.eq_true_of_and_left(R.clean(x), R.safe(y <> ys), safe), cut)
      Equal.trans(Lines, String.lines(x ++ ("\n" ++ tail)), (x ++ "") <> y <> ys, x <> y <> ys, p,
        Equal.cong(String, Lines, s => s <> y <> ys, x ++ "", x, empty(x)))

def assets(+xs: List<&2, R.Asset>) -> {R.decode_assets(R.asset_lines(xs)) == Some{xs} : Maybe<&2, List<&2, R.Asset>>}:
  match xs:
    case Nil{}:
      {==}
    case R.Asset{+id, R.Transfer{}, R.Recipients{+csv}, R.Units{+payment}, R.Units{+daily}, +second} <> +rest:
      +a : R.Asset = R.Asset{id, R.Transfer{}, R.Recipients{csv}, R.Units{payment}, R.Units{daily}, second}
      Equal.cong(Maybe<&2, List<&2, R.Asset>>, Maybe<&2, List<&2, R.Asset>>, m => R.prepend(a, m), R.decode_assets(R.asset_lines(rest)), Some{rest}, assets(rest))

def decode(+r: R.Rules) -> {R.decode(R.lines(r)) == Some{r} : Maybe<&2, R.Rules>}:
  match r:
    case R.Rules{+net, +id, R.Units{+fee}, R.Fiat{+currency, +pay, +cost}, +key, +xs}:
      Equal.cong(Maybe<&2, List<&2, R.Asset>>, Maybe<&2, R.Rules>, m => R.assemble(net, id, R.Units{fee}, R.Fiat{currency, pay, cost}, key, m),
        R.decode_assets(R.asset_lines(xs)), Some{xs}, assets(xs))

def nonempty(+xs: Lines, +safe: {R.safe(xs) == True{} : Bool}, +full: {List.is_empty(&2, String, xs) == False{} : Bool}) ->
  {String.lines(String.join(xs, "\n")) == xs : Lines}:
  match xs:
    case Nil{}:
      %full : choose(_, Unit, {String.lines(String.join([], "\n")) == [] : Lines})
      Unit{}
    case +x <> +rest:
      join(rest, x, safe)

def full(+r: R.Rules) -> {List.is_empty(&2, String, R.lines(r)) == False{} : Bool}:
  match r:
    case R.Rules{_, _, R.Units{_}, R.Fiat{_, _, _}, _, _}:
      {==}

law roundtrip:
  for +r: R.Rules
  for +ok: {R.valid(r) == True{} : Bool}
  {R.parse(R.show(r)) == Some{r} : Maybe<&2, R.Rules>}

def roundtrip(r, ok):
  +s = R.show(r)
  +ls = R.lines(r)
  +joined = nonempty(ls, B.eq_true_of_and_left(R.safe(ls), R.checks(r), ok), full(r))
  %Equal.sym(Lines, String.lines(s), ls, joined) : {R.verify(R.decode(_), s) == Some{r} : Maybe<&2, R.Rules>}
  %Equal.sym(Maybe<&2, R.Rules>, R.decode(ls), Some{r}, decode(r)) : {R.verify(_, s) == Some{r} : Maybe<&2, R.Rules>}
  %Equal.sym(Bool, R.valid(r), True{}, ok) : {R.accept(Bool.and(_, String.eq(s, s)), r) == Some{r} : Maybe<&2, R.Rules>}
  %S.eq_refl_sym(s) : {R.accept(_, r) == Some{r} : Maybe<&2, R.Rules>}
  {==}

def evidence(m: Maybe<&2, R.Rules>, s: String) -> Type:
  match m:
    case None{}:
      Unit
    case Some{r}:
      {R.show(r) == s : String}

def accepted(ok: Bool, +r: R.Rules, +s: String, +e: {Bool.and(R.valid(r), String.eq(R.show(r), s)) == ok : Bool}) -> evidence(R.accept(ok, r), s):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      S.eq_of_eq_true(R.show(r), s, B.eq_true_of_and_right(R.valid(r), String.eq(R.show(r), s), e))

def verified(+m: Maybe<&2, R.Rules>, +s: String) -> evidence(R.verify(m, s), s):
  match m:
    case None{}:
      Unit{}
    case Some{+r}:
      accepted(Bool.and(R.valid(r), String.eq(R.show(r), s)), r, s, {==})

law canonical:
  for +s: String
  for +r: R.Rules
  for +parsed: {R.parse(s) == Some{r} : Maybe<&2, R.Rules>}
  {R.show(r) == s : String}

def canonical(s, r, parsed):
  %parsed : evidence(_, s)
  verified(R.decode(String.lines(s)), s)

def current(+r: R.Rules) -> {String.starts_with(R.show(r), "version 1\n") == True{} : Bool}:
  match r:
    case R.Rules{_, _, R.Units{_}, R.Fiat{_, _, _}, _, _}:
      {==}

def refuse(+m: Maybe<&2, R.Rules>, +s: String, +parsed: {R.parse(s) == m : Maybe<&2, R.Rules>}, +bad: {String.starts_with(s, "version 1\n") == False{} : Bool}) ->
  {m == None{} : Maybe<&2, R.Rules>}:
  match m:
    case None{}:
      {==}
    case Some{+r}:
      +e = Equal.trans(Bool, True{}, String.starts_with(s, "version 1\n"), False{},
        Equal.sym(Bool, String.starts_with(s, "version 1\n"), True{},
          (%canonical(s, r, parsed) : {String.starts_with(_, "version 1\n") == True{} : Bool}
           current(r))), bad)
      %e : choose(_, Unit, {Some{r} == None{} : Maybe<&2, R.Rules>})
      Unit{}

law wrong_version:
  for +s: String
  for +bad: {String.starts_with(s, "version 1\n") == False{} : Bool}
  {R.parse(s) == None{} : Maybe<&2, R.Rules>}

def wrong_version(s, bad):
  refuse(R.parse(s), s, {==}, bad)

def absent(xs: List<&2, R.Asset>, +id: String) -> Type:
  match xs:
    case Nil{}:
      Unit
    case a <> rest:
      ({R.asset_name(a) == id : String} -> Empty) & absent(rest, id)

def lookup(result: Maybe<&2, R.Asset>, xs: List<&2, R.Asset>, id: String) -> Type:
  match result:
    case None{}:
      absent(xs, id)
    case Some{a}:
      {R.asset_name(a) == id : String}

def different(+x: String, +y: String, +no: {String.eq(x, y) == False{} : Bool}, +same: {x == y : String}) -> Empty:
  +yes = Equal.trans(Bool, True{}, String.eq(x, x), String.eq(x, y), S.eq_refl_sym(x),
    Equal.cong(String, Bool, s => String.eq(x, s), x, y, same))
  %Equal.trans(Bool, True{}, String.eq(x, y), False{}, yes, no) : choose(_, Unit, Empty)
  Unit{}

def skip(+result: Maybe<&2, R.Asset>, +a: R.Asset, +xs: List<&2, R.Asset>, +id: String, +no: {String.eq(R.asset_name(a), id) == False{} : Bool}, proof: lookup(result, xs, id)) ->
  lookup(result, a <> xs, id):
  match result:
    case None{}:
      (same => different(R.asset_name(a), id, no, same), proof)
    case Some{_}:
      proof

def lookup_step(hit: Bool, +a: R.Asset, +xs: List<&2, R.Asset>, +id: String, +eq: {String.eq(R.asset_name(a), id) == hit : Bool}, proof: lookup(R.find_in(xs, id), xs, id)) ->
  lookup(Bool.pick(Unit -> Maybe<&2, R.Asset>, hit, _ => Some{a}, _ => R.find_in(xs, id))(Unit{}), a <> xs, id):
  match hit:
    case True{}:
      S.eq_of_eq_true(R.asset_name(a), id, eq)
    case False{}:
      skip(R.find_in(xs, id), a, xs, id, eq, proof)

def lookup_list(+xs: List<&2, R.Asset>, +id: String) -> lookup(R.find_in(xs, id), xs, id):
  match xs:
    case Nil{}:
      Unit{}
    case +a <> +rest:
      lookup_step(String.eq(R.asset_name(a), id), a, rest, id, {==}, lookup_list(rest, id))

law find_exact:
  for +r: R.Rules
  for +id: String
  lookup(R.find(r, id), R.assets(r), id)

def find_exact(r, id):
  lookup_list(R.assets(r), id)
