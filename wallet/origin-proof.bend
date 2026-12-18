import Base
import ./origin.bend as O
import ../bitcoin/address.bend as Addr
import ../bitcoin/bip32.bend as Bip
import bend-mathlib@0.8.0.0/bool.bend as B
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-mathlib@0.8.0.0/string.bend as S

def public(key: Maybe<&2, Bip.Ext>, net: Addr.Network) -> Type:
  match key:
    case None{}:
      Empty
    case Some{Bip.Ext{version, depth, parent, child, chain, k}}:
      match k:
        case Bip.Private{x}:
          Empty
        case Bip.Public{x}:
          {version == Bip.pub.version(net) : Nat}

def no(-T: Type, h: {False{} == True{} : Bool}) -> T:
  Empty.absurd(T, B.false_ne_true()(h))

def both(a: Bool, +b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      no({Bool.and(False{}, b) == True{} : Bool}, ha)

# No extended private key and no key for another network passes the import check.
law public_only:
  for +key: Maybe<&2, Bip.Ext>
  for +steps: List<&2, Bip.Step>
  for +net: Addr.Network
  for ok: {O.key_ok(key, steps, net) == True{} : Bool}
  public(key, net)

def public_only(key, steps, net, ok):
  match key:
    case None{}:
      no(Empty, ok)
    case Some{Bip.Ext{+version, +depth, parent, +child, chain, k}}:
      match k:
        case Bip.Private{x}:
          no(Empty, ok)
        case Bip.Public{x}:
          +rest = Bool.and(Nat.is_eq(depth, 3n), O.origin(steps, child))
          N.eq_of_is_eq(version, Bip.pub.version(net), B.eq_true_of_and_left(Nat.is_eq(version, Bip.pub.version(net)), rest, ok))

# Every account public key at its own origin passes, so the check does not refuse everything.
law accepts_account:
  for +net: Addr.Network
  for parent: List<&2, Nat>
  for chain: List<&2, Nat>
  for x: List<&2, Nat>
  for a: Bip.Step
  for b: Bip.Step
  for +account: Nat
  for +child: Nat
  for h: {Nat.is_eq(child, Bip.child.number(True{}, account)) == True{} : Bool}
  {O.key_ok(Some{Bip.Ext{Bip.pub.version(net), 3n, parent, child, chain, Bip.Public{x}}}, [a, b, Bip.Step{account, True{}}], net) == True{} : Bool}

def accepts_account(net, parent, chain, x, a, b, account, child, h):
  both(Nat.is_eq(Bip.pub.version(net), Bip.pub.version(net)), Nat.is_eq(child, Bip.child.number(True{}, account)), N.is_eq_refl(Bip.pub.version(net)), h)

# A hardware import passes exactly when the derived address is the address shown on the device.
law shown_address:
  for first: String
  for address: String
  for ok: {O.confirmed(Some{address}, first) == True{} : Bool}
  {first == address : String}

def shown_address(first, address, ok):
  S.eq_of_eq_true(first, address, ok)

law accepts_shown:
  for address: String
  {O.confirmed(Some{address}, address) == True{} : Bool}

def accepts_shown(address):
  S.eq_refl(address)
