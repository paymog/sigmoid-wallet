import Base
import ./wire.bend as Wire
import ./message.bend as M
import ./request-spec.bend as S

def inserted(-signature: List<&2, Nat>, -message: List<&2, Nat>, signed: Maybe<&2, List<&2, Nat>>) -> Type:
  match signed:
    case None{}:
      Empty
    case Some{raw}:
      {List.take(&2, Nat, raw, 65n) == 1n <> signature : List<&2, Nat>} &
      {List.drop(&2, Nat, raw, 65n) == message : List<&2, Nat>}

def replacement(-raw: List<&2, Nat>, -signature: List<&2, Nat>, unsigned: Result<&2, &2, String, List<&2, Nat>>) -> Type:
  match unsigned:
    case Fail{_}:
      Unit
    case Done{message}:
      {raw == 1n <> List.append(&2, Nat, List.replicate(Nat, 64n, 0n), message) : List<&2, Nat>} &
      inserted(signature, message, Wire.insert(signature, message))

# The input has the same count and message as the output, with only its empty slot replaced.
law signature_replacement:
  for raw: List<&2, Nat>
  for signature: List<&2, Nat>
  for size: {List.length(&2, Nat, signature) == 64n : Nat}
  replacement(raw, signature, Wire.unsigned(raw))

law accepts_empty_slot:
  for first: Nat
  for rest: List<&2, Nat>
  {Wire.unsigned(1n <> List.append(&2, Nat, List.replicate(Nat, 64n, 0n), first <> rest)) ==
    Done{first <> rest} : Result<&2, &2, String, List<&2, Nat>>}

def reviewed(-raw: List<&2, Nat>, -message: List<&2, Nat>, -payer: List<&2, Nat>, -signature: List<&2, Nat>, request: Result<&2, &2, String, M.Request>) -> Type:
  match request:
    case Fail{_}:
      Unit
    case Done{M.Request{preimage, signer, lines}}:
      {raw == 1n <> List.append(&2, Nat, List.replicate(Nat, 64n, 0n), message) : List<&2, Nat>} &
      S.prepared(message, payer, Done{M.Request{preimage, signer, lines}}) &
      inserted(signature, preimage, Wire.insert(signature, preimage))

def review.and.sign(-raw: List<&2, Nat>, +payer: List<&2, Nat>, -signature: List<&2, Nat>, unsigned: Result<&2, &2, String, List<&2, Nat>>) -> Type:
  match unsigned:
    case Fail{_}:
      Unit
    case Done{message}:
      reviewed(raw, message, payer, signature, M.prepare(message, payer))

# The reviewed addresses decode to the message accounts, and signing preserves the message.
law reviewed_signature_replacement:
  for +raw: List<&2, Nat>
  for payer: List<&2, Nat>
  for +signature: List<&2, Nat>
  for +size: {List.length(&2, Nat, signature) == 64n : Nat}
  review.and.sign(raw, payer, signature, Wire.unsigned(raw))
