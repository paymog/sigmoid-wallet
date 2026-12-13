import Base
import ../address.bend as Address
import ../address-proof.bend as Proof
import ./address.bend as Evm
import ./intent.bend as Intent
import ./review.bend as Review

def recipient.ok(-expected: Address.Octets, -original: List<&2, String>, result: Maybe<&2, List<&2, String>>) -> Type:
  match result:
    case None{}:
      Unit
    case Some{Nil{}}:
      Empty
    case Some{Con{line, tail}}:
      {line <> tail == original : List<&2, String>} &
      {Evm.decode(line) == Some{expected} : Maybe<&2, Address.Octets>}

def line.exact(+expected: Address.Octets, +line: String, +tail: List<&2, String>, +result: Maybe<&2, String>, proof: Proof.roundtrip.ok(expected, line, s => Evm.decode(s), result)) -> recipient.ok(expected, line <> tail, Evm.reviewed.line(result, tail)):
  match result:
    case None{}:
      Unit{}
    case Some{shown}:
      (same, decoded) = proof
      (Equal.cong(String, List<&2, String>, s => s <> tail, shown, line, same), decoded)

def checked(+expected: Address.Octets, +lines: List<&2, String>) -> recipient.ok(expected, lines, Evm.checked(expected, lines)):
  match lines:
    case Nil{}:
      Unit{}
    case Con{line, tail}:
      +decoded = Evm.decode(line)
      line.exact(expected, line, tail, Address.verified(expected, line, decoded), Proof.roundtrip(expected, line, s => Evm.decode(s), decoded, {==}))

law reviewed_recipient:
  for hex: Address.Octets -> String
  for +plan: Intent.Plan
  recipient.ok(Evm.recipient(plan), Review.lines(hex, plan), Evm.review(hex, plan))

def reviewed_recipient(hex, plan):
  checked(Evm.recipient(plan), Review.lines(hex, plan))

def wrong_recipient_vector() -> {Evm.checked(List.replicate(Nat, 20n, 0n), ["Destination: 0x00000000000000000000000000000000000000ff"]) == None{} : Maybe<&2, List<&2, String>>}:
  {==}

def leading_zero_vector() -> {Evm.checked(List.append(&2, Nat, List.replicate(Nat, 19n, 0n), [255n]), ["Destination: 0x00000000000000000000000000000000000000ff"]) == Some{["Destination: 0x00000000000000000000000000000000000000ff"]} : Maybe<&2, List<&2, String>>}:
  {==}
