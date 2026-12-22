import Base
import ./wire.bend as Wire
import ./intent.bend as Intent

def int_then(n: Intent.Octets, suffix: Intent.Octets) -> Intent.Octets:
  List.append(&2, Nat, Wire.scalar(n), suffix)

def addr_then(addr: Intent.Octets, suffix: Intent.Octets) -> Intent.Octets:
  148n <> List.append(&2, Nat, addr, suffix)

def fields(t: Intent.Transfer) -> Intent.Octets:
  Intent.Transfer{id, nonce, tip, cap, gas, to, value} = t
  int_then(id, int_then(nonce, int_then(tip, int_then(cap, int_then(gas, addr_then(to, int_then(value, [128n, 192n])))))))

def native(+net: Intent.Network, nonce: Intent.Octets, tip: Intent.Octets, cap: Intent.Octets, gas: Intent.Octets, to: Intent.Octets, value: Intent.Octets) -> Intent.Plan:
  +transfer : Intent.Transfer = Intent.Transfer{Intent.chain(net), nonce, tip, cap, gas, to, value}
  +payload = fields(transfer)
  Intent.Plan{Wire.packet(payload), payload, net, transfer}
