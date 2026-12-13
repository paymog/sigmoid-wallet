import Base
import ../address.bend as Address
import bend-kit-base58@0.1.0.1/base58.bend as B58

def encode(key: Address.Octets) -> String:
  B58.encode(B58.chars(key))

def decoded(raw: Maybe<&2, String>) -> Maybe<&2, Address.Octets>:
  match raw:
    case None{}:
      None{}
    case Some{text}:
      Some{B58.octets(text)}

def decode(text: String) -> Maybe<&2, Address.Octets>:
  decoded(B58.decode(text))

def checked(+key: Address.Octets, +text: String) -> Maybe<&2, String>:
  Address.verified(key, text, decode(text))

def render(+key: Address.Octets) -> Maybe<&2, String>:
  checked(key, encode(key))
