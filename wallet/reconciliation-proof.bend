import Base
import ./chain.bend as C
import ./ledger.bend as L
import ./ledger-proof.bend as Balance
import bend-mathlib@0.8.0.0/string.bend as Str
import bend-mathlib@0.8.0.0/bool.bend as BoolProof
import bend-kit-int@0.2.0.0/int.bend as Int

def prepend(hit: Bool, coin: L.Coin, +rest: L.Ledger) -> L.Ledger:
  Bool.pick(L.Ledger, hit, coin <> rest, rest)

def matches(rows: L.Ledger, +point: String) -> L.Ledger:
  match rows:
    case Nil{}:
      []
    case Con{+head, tail}:
      +rest = matches(tail, point)
      Bool.pick(L.Ledger, String.eq(point, L.key(head)), head <> rest, rest)

def write(hit: Bool, coin: L.Coin, rows: L.Ledger) -> L.Ledger:
  match hit rows:
    case False{} _:
      rows
    case True{} Nil{}:
      [coin]
    case True{} Con{_, tail}:
      coin <> tail

def equal_hit(+a: String, +b: String, +p: String, e: {String.eq(a, b) == True{} : Bool}) -> {String.eq(p, a) == String.eq(p, b) : Bool}:
  %Str.eq_of_eq_true(a, b, e) : {String.eq(p, a) == String.eq(p, _) : Bool}
  {==}

def same_key(+a: String, +b: String, +p: String, x: {String.eq(p, a) == True{} : Bool}, y: {String.eq(p, b) == True{} : Bool}) -> {String.eq(a, b) == True{} : Bool}:
  %Str.eq_of_eq_true(p, a, x) : {String.eq(_, b) == True{} : Bool}
  y

def disjoint(+a: String, +b: String, +p: String, e: {String.eq(a, b) == False{} : Bool}, x: {String.eq(p, a) == True{} : Bool}, y: {String.eq(p, b) == True{} : Bool}) -> Empty:
  BoolProof.false_ne_true()(Equal.trans(Bool, False{}, String.eq(a, b), True{}, Equal.sym(Bool, String.eq(a, b), False{}, e), same_key(a, b, p, x, y)))

def replace(+hit: Bool, +coin: L.Coin, +head: L.Coin, +rest: L.Ledger) ->
  {Bool.pick(L.Ledger, hit, coin <> rest, rest) == write(hit, coin, Bool.pick(L.Ledger, hit, head <> rest, rest)) : L.Ledger}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def keep(+x: Bool, +y: Bool, +coin: L.Coin, +head: L.Coin, +rest: L.Ledger, clash: {x == True{} : Bool} -> {y == True{} : Bool} -> Empty) ->
  {Bool.pick(L.Ledger, y, head <> write(x, coin, rest), write(x, coin, rest)) == write(x, coin, Bool.pick(L.Ledger, y, head <> rest, rest)) : L.Ledger}:
  match x y:
    case True{} True{}:
      Empty.absurd({head <> write(True{}, coin, rest) == coin <> rest : L.Ledger}, clash({==}, {==}))
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def put(+same: Bool, +coin: L.Coin, +head: L.Coin, +tail: L.Ledger, +p: String, eq: {String.eq(L.key(coin), L.key(head)) == same : Bool},
  ih: {matches(L.observe(tail, coin), p) == write(String.eq(p, L.key(coin)), coin, matches(tail, p)) : L.Ledger}) ->
  {matches(L.put(same, coin, head, tail, _ => L.observe(tail, coin)), p) == write(String.eq(p, L.key(coin)), coin, matches(head <> tail, p)) : L.Ledger}:
  match same:
    case True{}:
      %equal_hit(L.key(coin), L.key(head), p, eq) : {matches(coin <> tail, p) == write(String.eq(p, L.key(coin)), coin, Bool.pick(L.Ledger, _, head <> matches(tail, p), matches(tail, p))) : L.Ledger}
      replace(String.eq(p, L.key(coin)), coin, head, matches(tail, p))
    case False{}:
      +x = String.eq(p, L.key(coin))
      +y = String.eq(p, L.key(head))
      +rest = matches(tail, p)
      %Equal.sym(L.Ledger, matches(L.observe(tail, coin), p), write(x, coin, rest), ih) : {prepend(y, head, _) == write(x, coin, matches(head <> tail, p)) : L.Ledger}
      keep(x, y, coin, head, rest, a => b => disjoint(L.key(coin), L.key(head), p, eq, a, b))

def first(+hit: Bool, +coin: L.Coin) -> {prepend(hit, coin, []) == write(hit, coin, []) : L.Ledger}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def update(+rows: L.Ledger, +coin: L.Coin, +p: String) ->
  {matches(L.observe(rows, coin), p) == write(String.eq(p, L.key(coin)), coin, matches(rows, p)) : L.Ledger}:
  match rows:
    case Nil{}:
      first(String.eq(p, L.key(coin)), coin)
    case Con{+head, +tail}:
      put(String.eq(L.key(coin), L.key(head)), coin, head, tail, p, {==}, update(tail, coin, p))

type LedgerEvent is Data:
  Apply{height: Nat, ids: List<&2, String>}
  Detach{ancestor: Nat}
  Refresh{}
  Observe{coin: L.Coin}

def journal(event: LedgerEvent, prior: C.History) -> C.History:
  match event:
    case Apply{height, ids}:
      C.apply(ids, height, prior)
    case Detach{ancestor}:
      C.rewind(prior, ancestor)
    case _:
      prior

def ledger(event: LedgerEvent, prior: L.Ledger) -> L.Ledger:
  match event:
    case Refresh{}:
      []
    case Observe{coin}:
      L.observe(prior, coin)
    case _:
      prior

def slot(event: LedgerEvent, p: String, prior: Maybe<&2, L.Coin>) -> Maybe<&2, L.Coin>:
  match event:
    case Refresh{}:
      None{}
    case Observe{+coin}:
      Bool.pick(Maybe<&2, L.Coin>, String.eq(p, L.key(coin)), Some{coin}, prior)
    case _:
      prior

def single(m: Maybe<&2, L.Coin>) -> L.Ledger:
  match m:
    case None{}:
      []
    case Some{c}:
      [c]

def point_step(+hit: Bool, +coin: L.Coin, +prior: Maybe<&2, L.Coin>) ->
  {write(hit, coin, single(prior)) == single(Bool.pick(Maybe<&2, L.Coin>, hit, Some{coin}, prior)) : L.Ledger}:
  match hit prior:
    case True{} None{}:
      {==}
    case True{} Some{_}:
      {==}
    case False{} _:
      {==}

def step(+e: LedgerEvent, +rows: L.Ledger, +p: String, +prior: Maybe<&2, L.Coin>, h: {matches(rows, p) == single(prior) : L.Ledger}) ->
  {matches(ledger(e, rows), p) == single(slot(e, p, prior)) : L.Ledger}:
  match e:
    case Refresh{}:
      {==}
    case Observe{+coin}:
      +hit = String.eq(p, L.key(coin))
      %point_step(hit, coin, prior) : {matches(L.observe(rows, coin), p) == _ : L.Ledger}
      %h : {matches(L.observe(rows, coin), p) == write(hit, coin, _) : L.Ledger}
      update(rows, coin, p)
    case Apply{_, _}:
      h
    case Detach{_}:
      h

def replay(events: List<&2, LedgerEvent>) -> L.Ledger:
  match events:
    case Nil{}:
      []
    case Con{e, rest}:
      ledger(e, replay(rest))

def reference(events: List<&2, LedgerEvent>, +p: String) -> Maybe<&2, L.Coin>:
  match events:
    case Nil{}:
      None{}
    case Con{e, rest}:
      slot(e, p, reference(rest, p))

law one_outpoint:
  for +events: List<&2, LedgerEvent>
  for +point: String
  {matches(replay(events), point) == single(reference(events, point)) : L.Ledger}

def one_outpoint(events, point):
  match events:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      step(e, replay(rest), point, reference(rest, point), one_outpoint(rest, point))

type Block is Data:
  Block{height: Nat, ids: List<&2, String>}

def Blocks() -> Data:
  List<&2, Block>

def flatten(blocks: Blocks) -> C.History:
  match blocks:
    case Nil{}:
      []
    case Con{Block{n, ids}, rest}:
      C.apply(ids, n, flatten(rest))

def canonical(blocks: Blocks, +tip: Nat) -> Blocks:
  match blocks:
    case Nil{}:
      []
    case Con{Block{+n, ids}, rest}:
      +tail = canonical(rest, tip)
      Bool.pick(Blocks, Nat.is_le(n, tip), Block{n, ids} <> tail, tail)

def trim(+events: List<&2, LedgerEvent>) -> Blocks:
  match events:
    case Nil{}:
      []
    case Con{Apply{n, ids}, tail}:
      Block{n, ids} <> trim(tail)
    case Con{Detach{n}, tail}:
      canonical(trim(tail), n)
    case Con{_, tail}:
      trim(tail)

def confirmed(events: List<&2, LedgerEvent>) -> C.History:
  match events:
    case Nil{}:
      []
    case Con{e, rest}:
      journal(e, confirmed(rest))

def same(+ok: Bool, +rows: C.History) -> {rows == Bool.pick(C.History, ok, rows, rows) : C.History}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def add_if(+ok: Bool, +item: C.Entry, +yes: C.History, +no: C.History) ->
  {C.retain(ok, item, Bool.pick(C.History, ok, yes, no)) == Bool.pick(C.History, ok, item <> yes, no) : C.History}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def selected(ok: Bool, ids: List<&2, String>, n: Nat, +tail: C.History) -> C.History:
  Bool.pick(C.History, ok, C.apply(ids, n, tail), tail)

def batch(+ids: List<&2, String>, +n: Nat, +tip: Nat, +prior: C.History, +keep: Bool, +e: {Nat.is_le(n, tip) == keep : Bool}) ->
  {C.rewind(C.apply(ids, n, prior), tip) == Bool.pick(C.History, keep, C.apply(ids, n, C.rewind(prior, tip)), C.rewind(prior, tip)) : C.History}:
  match ids:
    case Nil{}:
      same(keep, C.rewind(prior, tip))
    case Con{+id, +tail}:
      %Equal.sym(Bool, Nat.is_le(n, tip), keep, e) : {C.retain(_, C.Entry{n, id}, C.rewind(C.apply(tail, n, prior), tip)) == Bool.pick(C.History, keep, C.apply(id <> tail, n, C.rewind(prior, tip)), C.rewind(prior, tip)) : C.History}
      %Equal.sym(C.History, C.rewind(C.apply(tail, n, prior), tip), Bool.pick(C.History, keep, C.apply(tail, n, C.rewind(prior, tip)), C.rewind(prior, tip)), batch(tail, n, tip, prior, keep, e)) : {C.retain(keep, C.Entry{n, id}, _) == Bool.pick(C.History, keep, C.apply(id <> tail, n, C.rewind(prior, tip)), C.rewind(prior, tip)) : C.History}
      add_if(keep, C.Entry{n, id}, C.apply(tail, n, C.rewind(prior, tip)), C.rewind(prior, tip))

def pick_block(+ok: Bool, +n: Nat, +ids: List<&2, String>, +tail: Blocks) ->
  {Bool.pick(C.History, ok, C.apply(ids, n, flatten(tail)), flatten(tail)) == flatten(Bool.pick(Blocks, ok, Block{n, ids} <> tail, tail)) : C.History}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def detach(+blocks: Blocks, +tip: Nat) -> {C.rewind(flatten(blocks), tip) == flatten(canonical(blocks, tip)) : C.History}:
  match blocks:
    case Nil{}:
      {==}
    case Con{Block{+n, +ids}, +tail}:
      +ok = Nat.is_le(n, tip)
      %pick_block(ok, n, ids, canonical(tail, tip)) : {C.rewind(C.apply(ids, n, flatten(tail)), tip) == _ : C.History}
      %detach(tail, tip) : {C.rewind(C.apply(ids, n, flatten(tail)), tip) == selected(ok, ids, n, _) : C.History}
      batch(ids, n, tip, flatten(tail), ok, {==})

law canonical_journal:
  for +events: List<&2, LedgerEvent>
  {confirmed(events) == flatten(trim(events)) : C.History}

def canonical_journal(events):
  match events:
    case Nil{}:
      {==}
    case Con{Apply{+n, +ids}, +tail}:
      %canonical_journal(tail) : {C.apply(ids, n, confirmed(tail)) == C.apply(ids, n, _) : C.History}
      {==}
    case Con{Detach{+n}, +tail}:
      %detach(trim(tail), n) : {C.rewind(confirmed(tail), n) == _ : C.History}
      %canonical_journal(tail) : {C.rewind(confirmed(tail), n) == C.rewind(_, n) : C.History}
      {==}
    case Con{Refresh{}, tail}:
      canonical_journal(tail)
    case Con{Observe{_}, tail}:
      canonical_journal(tail)

def spenders(rows: L.Ledger) -> List<&2, String>:
  match rows:
    case Nil{}:
      []
    case Con{L.Coin{_, _, L.Spent{id}}, tail}:
      id <> spenders(tail)
    case Con{_, tail}:
      spenders(tail)

def projection(m: Maybe<&2, L.Coin>, credits: List<&2, Int.U64>, ids: List<&2, String>) -> Type:
  match m:
    case Some{L.Coin{_, value, L.Confirmed{}}}:
      {credits == [value] : List<&2, Int.U64>} & {ids == [] : List<&2, String>}
    case Some{L.Coin{_, _, L.Spent{id}}}:
      {credits == [] : List<&2, Int.U64>} & {ids == [id] : List<&2, String>}
    case _:
      {credits == [] : List<&2, Int.U64>} & {ids == [] : List<&2, String>}

def unique(+m: Maybe<&2, L.Coin>) -> projection(m, Balance.credits(single(m)), spenders(single(m))):
  match m:
    case None{}:
      ({==}, {==})
    case Some{L.Coin{_, _, L.Pending{}}}:
      ({==}, {==})
    case Some{L.Coin{_, _, L.Reserved{}}}:
      ({==}, {==})
    case Some{L.Coin{_, _, L.Immature{}}}:
      ({==}, {==})
    case Some{L.Coin{_, _, L.Confirmed{}}}:
      ({==}, {==})
    case Some{L.Coin{_, _, L.Spent{_}}}:
      ({==}, {==})

def report(m: Maybe<&2, L.Coin>, +rows: L.Ledger) -> Type:
  projection(m, Balance.credits(rows), spenders(rows))

law exclusive:
  for +events: List<&2, LedgerEvent>
  for +point: String
  report(reference(events, point), matches(replay(events), point)) &
  {L.spendable(replay(events)) == Balance.sum(Balance.credits(replay(events)), Some{Int.U64.from_u32(0)}) : Maybe<&2, Int.U64>}

def exclusive(events, point):
  %Equal.sym(L.Ledger, matches(replay(events), point), single(reference(events, point)), one_outpoint(events, point)) :
    report(reference(events, point), _) & {L.spendable(replay(events)) == Balance.sum(Balance.credits(replay(events)), Some{Int.U64.from_u32(0)}) : Maybe<&2, Int.U64>}
  (unique(reference(events, point)), Balance.accounting(replay(events)))
