import Base
import ./message.bend as M

# Solana compiled instructions: program index, compact account vector, compact data vector.
def transfer.bytes(program: Nat, dest: Nat, amount: List<&2, Nat>, rest: List<&2, Nat>) -> List<&2, Nat>:
  program <> 2n <> 0n <> dest <> 12n <> 2n <> 0n <> 0n <> 0n <> List.append(&2, Nat, amount, rest)

def destination(-keys: List<&2, List<&2, Nat>>, -writable: Nat, -program: Nat, -index: Nat, key: List<&2, Nat>) -> Type:
  {Nat.is_le(writable, program) == True{} : Bool} &
  {List.get(&2, List<&2, Nat>, keys, program) == Some{List.replicate(Nat, 32n, 0n)} : Maybe<&2, List<&2, Nat>>} &
  {Nat.is_lt(index, writable) == True{} : Bool} &
  {List.get(&2, List<&2, Nat>, keys, index) == Some{key} : Maybe<&2, List<&2, Nat>>}

def suffix(v0: Bool) -> List<&2, Nat>:
  match v0:
    case False{}:
      []
    case True{}:
      [0n]

# Walk the reviewed rows and reconstruct exactly the instruction vector, including its end.
def transfers(rows: List<&2, M.Transfer>, -left: Nat, -xs: List<&2, Nat>, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool) -> Type:
  match rows:
    case Nil{}:
      {left == 0n : Nat} & {xs == suffix(v0) : List<&2, Nat>}
    case Con{M.Transfer{dest, amount}, rest}:
      &program: Nat -> &index: Nat -> &remaining: Nat -> &tail: List<&2, Nat> ->
      {left == 1n+remaining : Nat} &
      {List.length(&2, Nat, amount) == 8n : Nat} &
      {xs == transfer.bytes(program, index, amount, tail) : List<&2, Nat>} &
      destination(keys, writable, program, index, dest) &
      transfers(rest, remaining, tail, keys, writable, v0)

def accepted.destination(-keys: List<&2, List<&2, Nat>>, -writable: Nat, -program: Nat, -index: Nat, result: Result<&2, &2, String, List<&2, Nat>>) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{key}:
      destination(keys, writable, program, index, key)

def accepted.instructions(-count: Nat, -xs: List<&2, Nat>, -keys: List<&2, List<&2, Nat>>, -writable: Nat, -v0: Bool, result: Result<&2, &2, String, List<&2, M.Transfer>>) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{rows}:
      transfers(rows, count, xs, keys, writable, v0)
