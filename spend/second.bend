import Base
import ./rules.bend as R

type Attestation is Data:
  Attestation{code: String, expiry: String, signature: String}

def lines(a: Attestation) -> List<&2, String>:
  Attestation{code, expiry, signature} = a
  ["attestation 1", code, expiry, signature, ""]

def show(a: Attestation) -> String:
  String.join(lines(a), "\n")

def timestamp(+s: String) -> Bool:
  Nat.is_le(String.length(s), 10n) && R.uint(s)

def valid(a: Attestation) -> Bool:
  Attestation{code, expiry, signature} = a
  R.hex(code, 64n) && timestamp(expiry) && R.hex(signature, 128n)

def accept(ok: Bool, a: Attestation) -> Maybe<&2, Attestation>:
  match ok:
    case True{}:
      Some{a}
    case False{}:
      None{}

def decode(xs: List<&2, String>) -> Maybe<&2, Attestation>:
  match xs:
    case [_, code, expiry, signature, _]:
      Some{Attestation{code, expiry, signature}}
    case _:
      None{}

def verify(m: Maybe<&2, Attestation>, text: String) -> Maybe<&2, Attestation>:
  match m:
    case None{}:
      None{}
    case Some{+a}:
      accept(Bool.and(valid(a), String.eq(show(a), text)), a)

def parse(+text: String) -> Maybe<&2, Attestation>:
  verify(decode(String.lines(text)), text)

def message(code: String, expiry: String) -> String:
  "sigmoid-attest-v1\n" ++ (code ++ ("\n" ++ expiry))

def above(limit: Maybe<&2, Word(256n)>, total: Word(256n)) -> Maybe<&2, Bool>:
  match limit:
    case None{}:
      None{}
    case Some{w}:
      Some{Cmp.is_lt(Word.cmp(256n, w, total))}

def threshold(found: Maybe<&2, R.Asset>, total: Word(256n)) -> Maybe<&2, Bool>:
  match found:
    case None{}:
      None{}
    case Some{R.Asset{_, _, _, _, _, +second}}:
      Bool.pick(Unit -> Maybe<&2, Bool>, String.eq(second, "-"), _ => Some{False{}}, _ => above(R.limit(second), total))(Unit{})

def required(r: R.Rules, id: String, total: Word(256n)) -> Maybe<&2, Bool>:
  threshold(R.find(r, id), total)

def current(+now: Nat, expiry: Maybe<&2, Nat>) -> Bool:
  match expiry:
    case None{}:
      False{}
    case Some{+end}:
      Bool.and(Nat.is_le(now, end), Nat.is_le(end, Nat.add(now, 604800n)))

def require(ok: Bool, reason: String, rest: List<&2, String>) -> List<&2, String>:
  match ok:
    case False{}:
      reason <> rest
    case True{}:
      rest

def check(need: Maybe<&2, Bool>, key: Maybe<&2, String>, code: String, now: Nat, own: String, found: Maybe<&2, Attestation>, verified: Bool) -> List<&2, String>:
  match need:
    case None{}:
      ["unknown second approval threshold"]
    case Some{False{}}:
      []
    case Some{True{}}:
      match key found:
        case None{} _:
          ["missing approver key"]
        case Some{_} None{}:
          ["second approval required"]
        case Some{pk} Some{Attestation{challenge, expiry, _}}:
          require(Bool.not(String.eq(pk, own)), "self-approval refused",
            require(String.eq(challenge, code), "second approval code mismatch",
              require(current(now, Nat.read(expiry)), "second approval expired or more than seven days ahead",
                require(verified, "invalid second approval signature", []))))

def decide(+rules: R.Rules, id: String, total: Word(256n), code: String, now: Nat, own: String, found: Maybe<&2, Attestation>, verified: Bool) -> List<&2, String>:
  check(required(rules, id, total), R.approver(rules), code, now, own, found, verified)
