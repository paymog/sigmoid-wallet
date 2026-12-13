import Base
import ./LAWS.bend as Laws
import ./wire.bend as Wire
import ./message.bend as M
import ./request-spec.bend as S
import ./request-proof.bend as P

def empty.prefix(-n: Nat, -xs: List<&2, Nat>, result: Result<&2, &2, String, List<&2, Nat>>) -> Type:
  match result:
    case Fail{_}:
      Unit
    case Done{message}:
      {xs == List.append(&2, Nat, List.replicate(Nat, n, 0n), message) : List<&2, Nat>}

def empty.cons(-n: Nat, -rest: List<&2, Nat>, +result: Result<&2, &2, String, List<&2, Nat>>, proof: empty.prefix(n, rest, result)) -> empty.prefix(1n+n, 0n <> rest, result):
  match result:
    case Fail{_}:
      Unit{}
    case Done{message}:
      %proof : {0n <> rest == 0n <> _ : List<&2, Nat>}
      {==}

def empty.exact(+n: Nat, +xs: List<&2, Nat>) -> empty.prefix(n, xs, Wire.skip.empty(n, xs)):
  match n xs:
    case _ Nil{}:
      Unit{}
    case 0n Con{h, rest}:
      {==}
    case 1n+p Con{0n, rest}:
      empty.cons(p, rest, Wire.skip.empty(p, rest), empty.exact(p, rest))
    case 1n+p Con{1n+nonzero, _}:
      Unit{}

def append.take(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {List.take(&2, Nat, List.append(&2, Nat, xs, ys), List.length(&2, Nat, xs)) == xs : List<&2, Nat>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Con{h, rest}:
      %append.take(rest, ys) : {h <> List.take(&2, Nat, List.append(&2, Nat, rest, ys), List.length(&2, Nat, rest)) == h <> _ : List<&2, Nat>}
      {==}

def append.drop(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> {List.drop(&2, Nat, List.append(&2, Nat, xs, ys), List.length(&2, Nat, xs)) == ys : List<&2, Nat>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{_, _}:
          {==}
    case Con{_, rest}:
      append.drop(rest, ys)

def insert.exact(+signature: List<&2, Nat>, +message: List<&2, Nat>, +size: {List.length(&2, Nat, signature) == 64n : Nat}) -> Laws.inserted(signature, message, Wire.insert(signature, message)):
  %Equal.sym(Nat, List.length(&2, Nat, signature), 64n, size) : Laws.inserted(signature, message, Wire.insert.checked(Nat.is_eq(_, 64n), signature, message))
  +body = List.append(&2, Nat, signature, message)
  part = {(%size : {1n <> List.take(&2, Nat, body, _) == 1n <> signature : List<&2, Nat>}; %append.take(signature, message) : {1n <> List.take(&2, Nat, body, List.length(&2, Nat, signature)) == 1n <> _ : List<&2, Nat>}; {==}) : {1n <> List.take(&2, Nat, body, 64n) == 1n <> signature : List<&2, Nat>}}
  tail = {(%size : {List.drop(&2, Nat, body, _) == message : List<&2, Nat>}; append.drop(signature, message)) : {List.drop(&2, Nat, body, 64n) == message : List<&2, Nat>}}
  (part, tail)

def replace.exact(+result: Result<&2, &2, String, List<&2, Nat>>, -rest: List<&2, Nat>, +signature: List<&2, Nat>, size: {List.length(&2, Nat, signature) == 64n : Nat}, shape: empty.prefix(64n, rest, result)) -> Laws.replacement(1n <> rest, signature, result):
  match result:
    case Fail{_}:
      Unit{}
    case Done{message}:
      raw = {(%shape : {1n <> rest == 1n <> _ : List<&2, Nat>}; {==}) : {1n <> rest == 1n <> List.append(&2, Nat, List.replicate(Nat, 64n, 0n), message) : List<&2, Nat>}}
      (raw, insert.exact(signature, message, size))

def Laws.signature_replacement(raw, signature, size):
  match raw:
    case Con{1n, +rest}:
      replace.exact(Wire.skip.empty(64n, rest), rest, signature, size, empty.exact(64n, rest))
    case Nil{}:
      Unit{}
    case Con{0n, _}:
      Unit{}
    case Con{2n+other, _}:
      Unit{}

def Laws.accepts_empty_slot(first, rest):
  {==}

def reviewed.exact(-raw: List<&2, Nat>, -message: List<&2, Nat>, -payer: List<&2, Nat>, +signature: List<&2, Nat>, +request: Result<&2, &2, String, M.Request>, size: {List.length(&2, Nat, signature) == 64n : Nat}, prepared: S.prepared(message, payer, request), original: {raw == 1n <> List.append(&2, Nat, List.replicate(Nat, 64n, 0n), message) : List<&2, Nat>}) -> Laws.reviewed(raw, message, payer, signature, request):
  match request:
    case Fail{_}:
      Unit{}
    case Done{M.Request{preimage, _, _}}:
      (original, (prepared, insert.exact(signature, preimage, size)))

def review.and.sign.exact(-raw: List<&2, Nat>, +payer: List<&2, Nat>, +signature: List<&2, Nat>, +r: Result<&2, &2, String, List<&2, Nat>>, size: {List.length(&2, Nat, signature) == 64n : Nat}, replaced: Laws.replacement(raw, signature, r)) -> Laws.review.and.sign(raw, payer, signature, r):
  match r:
    case Fail{_}:
      Unit{}
    case Done{message}:
      (original, _) = replaced
      reviewed.exact(raw, message, payer, signature, M.prepare(message, payer), size, P.prepare.exact(message, payer), original)

def Laws.reviewed_signature_replacement(raw, payer, signature, size):
  review.and.sign.exact(raw, payer, signature, Wire.unsigned(raw), size, Laws.signature_replacement(raw, signature, size))
