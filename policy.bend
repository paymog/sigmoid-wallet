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

def bound(scope: String, signer: String, text: String, digest: String) -> Request:
  Request{scope, signer, digest ++ ("\n" ++ text)}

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

def ascii(s: String) -> Bool:
  match s:
    case SNil{}:
      True{}
    case SCon{Chr{c}, rest}:
      Bool.and(U32.is_lt(c, 128), ascii(rest))

def valid_input(+r: Request) -> Bool:
  Request{_, _, text} = r
  Bool.and(ascii(text), encodable(r))

def dispatch(-A: Type, ok: Bool, mode: Mode, code: String, reject: String -> A, publish: String -> A, send: Unit -> A) -> A:
  match ok mode:
    case True{} _:
      send(Unit{})
    case False{} Review{}:
      publish(code)
    case False{} Sign{_}:
      reject("Approval mismatch. Review this request again.")

def start(-A: Type, valid: Bool, +r: Request, +mode: Mode, hash: Bytes.Bytes -> (String -> A) -> A, reject: String -> A, publish: String -> A, send: Unit -> A) -> A:
  match valid:
    case False{}:
      reject("Invalid review frame")
    case True{}:
      hash(packed(r), +code => dispatch(A, permits(mode, code), mode, code, reject, publish, send))

def authorize(-A: Type, +r: Request, mode: Mode, hash: Bytes.Bytes -> (String -> A) -> A, reject: String -> A, publish: String -> A, send: Unit -> A) -> A:
  start(A, valid_input(r), r, mode, hash, reject, publish, send)
