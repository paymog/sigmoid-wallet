import Base
import ../address.bend as Address
import ./intent.bend as Intent
import ./review.bend as Review

def recipient(plan: Intent.Plan) -> Address.Octets:
  Intent.Plan{_, _, _, Intent.Transfer{_, _, _, _, _, to, _}} = plan
  to

def decode.prefix(ok: Bool, line: String) -> Maybe<&2, Address.Octets>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Address.hex.decode(String.drop(line, 13n))

def decode(+line: String) -> Maybe<&2, Address.Octets>:
  decode.prefix(String.starts_with(line, "Destination: "), line)

def reviewed.line(ok: Maybe<&2, String>, tail: List<&2, String>) -> Maybe<&2, List<&2, String>>:
  match ok:
    case None{}:
      None{}
    case Some{line}:
      Some{line <> tail}

def checked(expected: Address.Octets, lines: List<&2, String>) -> Maybe<&2, List<&2, String>>:
  match lines:
    case Nil{}:
      None{}
    case Con{+line, tail}:
      reviewed.line(Address.verified(expected, line, decode(line)), tail)

def review(hex: Address.Octets -> String, +plan: Intent.Plan) -> Maybe<&2, List<&2, String>>:
  checked(recipient(plan), Review.lines(hex, plan))
