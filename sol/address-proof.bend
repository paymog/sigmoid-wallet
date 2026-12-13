import Base
import ./address.bend as Sol
import ../address.bend as Address
import ../address-proof.bend as Proof

def rendered(-key: Address.Octets, result: Maybe<&2, String>) -> Type:
  Proof.roundtrip.ok(key, Sol.encode(key), text => Sol.decode(text), result)

def render(+key: Address.Octets) -> rendered(key, Sol.render(key)):
  +text = Sol.encode(key)
  Proof.roundtrip(key, text, s => Sol.decode(s), Sol.decode(text), {==})

def leading_zero_vector() -> {Sol.render(List.append(&2, Nat, List.replicate(Nat, 31n, 0n), [255n])) == Some{"11111111111111111111111111111115Q"} : Maybe<&2, String>}:
  {==}
