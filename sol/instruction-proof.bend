import Base
import ./message.bend as M
import ./intent.bend as I

def truth(T: Type, x: Bool) -> Type:
  match x:
    case False{}:
      Unit
    case True{}:
      T

def false.elim(-T: Type, h: {False{} == True{} : Bool}) -> T:
  %h : truth(T, _)
  Unit{}

def nat.equal(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      false.elim({0n == 1n+y : Nat}, h)
    case 1n+x 0n:
      false.elim({1n+x == 0n : Nat}, h)
    case 1n+x 1n+y:
      %nat.equal(x, y, h) : {1n+x == 1n+_ : Nat}
      {==}
def and.left(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      false.elim({False{} == True{} : Bool}, h)

def and.right(+a: Bool, +b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      false.elim({b == True{} : Bool}, h)

def lists.equal(+xs: List<&2, Nat>, +ys: List<&2, Nat>, +h: {M.same(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, Nat>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, yt}:
      false.elim({[] == y <> yt : List<&2, Nat>}, h)
    case Con{x, xt} Nil{}:
      false.elim({x <> xt == [] : List<&2, Nat>}, h)
    case Con{x, xt} Con{y, yt}:
      %nat.equal(x, y, and.left(Nat.is_eq(x, y), M.same(xt, yt), h)) : {x <> xt == _ <> yt : List<&2, Nat>}
      %lists.equal(xt, yt, and.right(Nat.is_eq(x, y), M.same(xt, yt), h)) : {x <> xt == x <> _ : List<&2, Nat>}
      {==}

def destination.exact(-keys: List<&2, List<&2, Nat>>, -writable: Nat, -program: Nat, -index: Nat, +ok: Bool, +look: Maybe<&2, List<&2, Nat>>, readonly: {Nat.is_le(writable, program) == True{} : Bool}, system: {List.get(&2, List<&2, Nat>, keys, program) == Some{List.replicate(Nat, 32n, 0n)} : Maybe<&2, List<&2, Nat>>}, check: {Nat.is_lt(index, writable) == ok : Bool}, field: {List.get(&2, List<&2, Nat>, keys, index) == look : Maybe<&2, List<&2, Nat>>}) -> I.accepted.destination(keys, writable, program, index, M.resolve.destination(ok, look)):
  match ok look:
    case False{} _:
      Unit{}
    case True{} None{}:
      Unit{}
    case True{} Some{_}:
      (readonly, (system, (check, field)))

def program.exact(+keys: List<&2, List<&2, Nat>>, +writable: Nat, -program: Nat, +index: Nat, +ok: Bool, +pid: List<&2, Nat>, readonly: {Nat.is_le(writable, program) == True{} : Bool}, field: {List.get(&2, List<&2, Nat>, keys, program) == Some{pid} : Maybe<&2, List<&2, Nat>>}, check: {M.same(pid, List.replicate(Nat, 32n, 0n)) == ok : Bool}) -> I.accepted.destination(keys, writable, program, index, M.resolve.program(ok, keys, writable, index)):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      system = Equal.trans(Maybe<&2, List<&2, Nat>>, List.get(&2, List<&2, Nat>, keys, program), Some{pid}, Some{List.replicate(Nat, 32n, 0n)}, field, Equal.cong(List<&2, Nat>, Maybe<&2, List<&2, Nat>>, x => Some{x}, pid, List.replicate(Nat, 32n, 0n), lists.equal(pid, List.replicate(Nat, 32n, 0n), check)))
      destination.exact(keys, writable, program, index, Nat.is_lt(index, writable), List.get(&2, List<&2, Nat>, keys, index), readonly, system, {==}, {==})

def readonly.exact(+keys: List<&2, List<&2, Nat>>, +writable: Nat, -program: Nat, +index: Nat, +ok: Bool, +pid: Maybe<&2, List<&2, Nat>>, check: {Nat.is_le(writable, program) == ok : Bool}, field: {List.get(&2, List<&2, Nat>, keys, program) == pid : Maybe<&2, List<&2, Nat>>}) -> I.accepted.destination(keys, writable, program, index, M.resolve.readonly(ok, pid, keys, writable, index)):
  match ok pid:
    case False{} _:
      Unit{}
    case True{} None{}:
      Unit{}
    case True{} Some{id}:
      program.exact(keys, writable, program, index, M.same(id, List.replicate(Nat, 32n, 0n)), id, check, field, {==})

def resolve.exact(+keys: List<&2, List<&2, Nat>>, +writable: Nat, +program: Nat, +index: Nat) -> I.accepted.destination(keys, writable, program, index, M.resolve(keys, writable, program, index)):
  readonly.exact(keys, writable, program, index, Nat.is_le(writable, program), List.get(&2, List<&2, Nat>, keys, program), {==}, {==})

def finish.exact(+v0: Bool, +rest: List<&2, Nat>, -keys: List<&2, List<&2, Nat>>, -writable: Nat) -> I.accepted.instructions(0n, rest, keys, writable, v0, M.finish(v0, rest)):
  match v0 rest:
    case True{} Con{0n, Nil{}}:
      ({==}, {==})
    case False{} Nil{}:
      ({==}, {==})
    case True{} Nil{}:
      Unit{}
    case True{} Con{0n, Con{_, _}}:
      Unit{}
    case True{} Con{1n+_, _}:
      Unit{}
    case False{} Con{_, _}:
      Unit{}

def prepend.exact(+tail: List<&2, Nat>, +n: Nat, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool, +program: Nat, +index: Nat, +amount: List<&2, Nat>, +key: List<&2, Nat>, +r: Result<&2, &2, String, List<&2, M.Transfer>>, size: {List.length(&2, Nat, amount) == 8n : Nat}, resolution: I.destination(keys, writable, program, index, key), proof: I.accepted.instructions(n, tail, keys, writable, v0, r)) -> I.accepted.instructions(1n+n, I.transfer.bytes(program, index, amount, tail), keys, writable, v0, M.prepend(M.Transfer{key, amount}, r)):
  match r:
    case Fail{_}:
      Unit{}
    case Done{_}:
      (program, (index, (n, (tail, ({==}, (size, ({==}, (resolution, proof))))))))

def step.exact(+tail: List<&2, Nat>, +n: Nat, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool, +program: Nat, +index: Nat, +amount: List<&2, Nat>, +resolved: Result<&2, &2, String, List<&2, Nat>>, +r: Result<&2, &2, String, List<&2, M.Transfer>>, size: {List.length(&2, Nat, amount) == 8n : Nat}, resolution: I.accepted.destination(keys, writable, program, index, resolved), proof: I.accepted.instructions(n, tail, keys, writable, v0, r)) -> I.accepted.instructions(1n+n, I.transfer.bytes(program, index, amount, tail), keys, writable, v0, Result.bind(&2, &2, String, List<&2, Nat>, List<&2, M.Transfer>, resolved, key => M.prepend(M.Transfer{key, amount}, r))):
  match resolved:
    case Fail{_}:
      Unit{}
    case Done{key}:
      prepend.exact(tail, n, keys, writable, v0, program, index, amount, key, r, size, resolution, proof)

def truncated.exact(-n: Nat, -xs: List<&2, Nat>, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool, +r: Result<&2, &2, String, List<&2, Nat>>) -> I.accepted.instructions(n, xs, keys, writable, v0, Result.bind(&2, &2, String, List<&2, Nat>, List<&2, M.Transfer>, r, _ => Fail{"Truncated Solana transfer amount"})):
  match r:
    case Fail{_}:
      Unit{}
    case Done{_}:
      Unit{}

def instructions.exact(+n: Nat, +xs: List<&2, Nat>, +keys: List<&2, List<&2, Nat>>, +writable: Nat, +v0: Bool) -> I.accepted.instructions(n, xs, keys, writable, v0, M.instructions(n, xs, keys, writable, v0)):
  match n xs:
    case 0n rest:
      finish.exact(v0, rest, keys, writable)
    case 1n+p Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, tail}}}}}}}}}}}}}}}}}:
      step.exact(tail, p, keys, writable, v0, program, dest, [a, b, c, d, e, f, g, h], M.resolve(keys, writable, program, dest), M.instructions(p, tail, keys, writable, v0), {==}, resolve.exact(keys, writable, program, dest), instructions.exact(p, tail, keys, writable, v0))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Nil{}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{_, Nil{}}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{_, Con{_, Nil{}}}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Con{program, Con{2n, Con{0n, Con{dest, Con{12n, Con{2n, Con{0n, Con{0n, Con{0n, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}}}}}}}}}}}}:
      truncated.exact(n, xs, keys, writable, v0, M.resolve(keys, writable, program, dest))
    case 1n+_ Nil{}:
      Unit{}
    case 1n+_ Con{_, Nil{}}:
      Unit{}
    case 1n+_ Con{_, Con{0n, _}}:
      Unit{}
    case 1n+_ Con{_, Con{1n, _}}:
      Unit{}
    case 1n+_ Con{_, Con{3n+_, _}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Nil{}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{1n+_, _}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Nil{}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Nil{}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{0n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{1n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{2n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{3n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{4n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{5n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{6n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{7n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{8n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{9n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{10n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{11n, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{13n+_, _}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Nil{}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{0n, _}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{1n, _}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{3n+_, _}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{2n, Nil{}}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{2n, Con{1n+_, _}}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{2n, Con{0n, Nil{}}}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{2n, Con{0n, Con{1n+_, _}}}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{2n, Con{0n, Con{0n, Nil{}}}}}}}}}:
      Unit{}
    case 1n+_ Con{_, Con{2n, Con{0n, Con{_, Con{12n, Con{2n, Con{0n, Con{0n, Con{1n+_, _}}}}}}}}}:
      Unit{}
