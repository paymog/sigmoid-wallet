import Base
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip

def is_public(k: Bip.Key) -> Bool:
  match k:
    case Bip.Private{_}:
      False{}
    case Bip.Public{_}:
      True{}

def origin(steps: List<&2, Bip.Step>, +child: Nat) -> Bool:
  match steps:
    case Con{_, Con{_, Con{Bip.Step{account, True{}}, Nil{}}}}:
      Nat.is_eq(child, Bip.child.number(True{}, account))
    case _:
      False{}

def key_ok(key: Maybe<&2, Bip.Ext>, steps: List<&2, Bip.Step>, net: Addr.Network) -> Bool:
  match key:
    case None{}:
      False{}
    case Some{Bip.Ext{version, depth, _, child, _, k}}:
      Bool.and(is_public(k), Bool.and(Nat.is_eq(version, Bip.pub.version(net)), Bool.and(Nat.is_eq(depth, 3n), origin(steps, child))))

def public_key(m: Maybe<&2, Addr.Check>, steps: List<&2, Bip.Step>, net: Addr.Network) -> Bool:
  match m:
    case Some{Addr.Check{payload, _}}:
      key_ok(Bip.ext.read(payload), steps, net)
    case None{}:
      False{}

# A hardware import supplies the first receive address shown on the device.
def confirmed(shown: Maybe<&2, String>, first: String) -> Bool:
  match shown:
    case None{}:
      True{}
    case Some{address}:
      String.eq(first, address)
