import Base
import ./intent.bend as I
import ./encode.bend as E
import ./wire.bend as W
import ../amount.bend as Amount

type Payment is Data:
  Payment{network: I.Network, nonce: I.Octets, tip: I.Octets, cap: I.Octets, gas: I.Octets, contract: I.Octets, recipient: I.Octets, units: I.Octets}

def calldata(to: I.Octets, units: I.Octets) -> I.Octets:
  169n <> 5n <> 156n <> 187n <> List.append(&2, Nat, List.replicate(Nat, 12n, 0n), List.append(&2, Nat, to, units))

def encode(~call: I.Octets -> I.Octets -> I.Octets, p: Payment) -> I.Octets:
  Payment{net, nonce, tip, cap, gas, contract, to, units} = p
  tail : I.Octets = 128n <> 184n <> 68n <> List.append(&2, Nat, call(to, units), [192n])
  E.int_then(I.chain(net), E.int_then(nonce, E.int_then(tip, E.int_then(cap, E.int_then(gas, E.addr_then(contract, tail))))))

def fields(p: Payment) -> I.Octets:
  encode(~calldata, p)

def raw(p: Payment) -> I.Octets:
  W.packet(fields(p))

def signed(p: Payment, sig: I.Octets) -> I.Octets:
  W.signed_packet(fields(p), sig)

def lines(~hex: I.Octets -> String, p: Payment) -> List<&2, String>:
  Payment{+net, nonce, tip, cap, gas, contract, to, units} = p
  ["Network: " ++ I.name(net) ++ " chain ID: " ++ Amount.decimal(I.chain(net)),
   "ERC-20 contract: 0x" ++ hex(contract), "Recipient: 0x" ++ hex(to),
   "Base units: " ++ Amount.decimal(units), "Nonce: " ++ Amount.decimal(nonce),
   "Gas limit: " ++ Amount.decimal(gas), "Max priority fee: " ++ Amount.decimal(tip) ++ " wei/gas",
   "Max fee: " ++ Amount.decimal(cap) ++ " wei/gas", "Contract behavior is not verified."]

def unpack(t: I.Transfer, net: I.Network, +suffix: I.Octets) -> Payment:
  I.Transfer{_, nonce, tip, cap, gas, contract, _} = t
  Payment{net, nonce, tip, cap, gas, contract, List.take(&2, Nat, List.drop(&2, Nat, suffix, 18n), 20n), List.take(&2, Nat, List.drop(&2, Nat, suffix, 38n), 32n)}

def canonical(input: I.Octets, p: Payment) -> Bool:
  I.equal_bytes(input, raw(p))

def scope(net: I.Network) -> String:
  I.scope(net) ++ ":erc20"

def admit(input: I.Octets, +p: Payment) -> I.Parse(Payment):
  do Result<&2, &2, String, Payment>:
    _ : Unit <- I.check(canonical(input, p), "Expected canonical ERC-20 transfer with zero native value")
    return p

def prefix(payload: I.Octets, offset: Nat) -> I.Octets:
  List.append(&2, Nat, List.take(&2, Nat, payload, offset), [128n, 192n])

def fields_at(~accept: I.Octets -> @+p:Payment -> I.Parse(Payment), input: I.Octets, +net: I.Network, +payload: I.Octets, +offset: Nat) -> I.Parse(Payment):
  do Result<&2, &2, String, Payment>:
    t : I.Transfer <- I.decode(prefix(payload, offset), net)
    accept(input, unpack(t, net, List.drop(&2, Nat, payload, offset)))

def body(~accept: I.Octets -> @+p:Payment -> I.Parse(Payment), input: I.Octets, net: I.Network, +payload: I.Octets) -> I.Parse(Payment):
  +size = List.length(&2, Nat, payload)
  do Result<&2, &2, String, Payment>:
    _ : Unit <- I.check(Nat.is_le(71n, size) && Nat.is_le(size, 188n), "Invalid ERC-20 payload length")
    fields_at(~accept, input, net, payload, Nat.sub(size, 71n))

def prepare(+input: I.Octets, net: I.Network) -> I.Parse(Payment):
  do Result<&2, &2, String, Payment>:
    payload : I.Octets <- I.body(input)
    body(~admit, input, net, payload)
