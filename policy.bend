import Base
import bend-kit-bytes@0.3.3.5/bytes.bend as Bytes

type Mode is Data:
  Review{}
  Sign{code: String}

def permits(mode: Mode, expected: String) -> Bool:
  match mode:
    case Review{}:
      False{}
    case Sign{code}:
      String.eq(code, expected)

type Request is Data:
  Request{scope: String, signer: String, text: String}

def field(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{c, rest}:
      Bool.and(Bool.not(Char.is_eq(c, '\n')), field(rest))

def valid(r: Request) -> Bool:
  Request{scope, signer, _} = r
  Bool.and(field(scope), field(signer))

def frame(r: Request) -> String:
  Request{scope, signer, text} = r
  "sigmoid-review-v1\n" ++ (scope ++ ("\n" ++ (signer ++ ("\n" ++ text))))

def packed(+r: Request) -> Bytes.Bytes:
  Bytes.from_string(frame(r))

def octets(+r: Request) -> String:
  Bytes.to_string(packed(r))

def encodable(+r: Request) -> Bool:
  Bool.and(valid(r), String.eq(octets(r), frame(r)))

def header(r: Request) -> String:
  Request{scope, signer, _} = r
  "Review: " ++ scope ++ "  signer: " ++ signer
